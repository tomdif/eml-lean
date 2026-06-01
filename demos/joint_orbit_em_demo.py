#!/usr/bin/env python3
"""Joint orbit association plus spectral/cocycle fitting.

The breaker demo showed that unlabeled orbit reconstruction is the weak link:
the spectral/cocycle law fits well with true labels, but degraded track labels
can corrupt the weaker spectral mode. This script adds a small EM-style loop:

1. Build initial tracks with the greedy tracker from the breaker demo.
2. Fit the shared two-mode spectral law and quadratic carrier.
3. Use the fitted law to re-score observations against every orbit hypothesis.
4. Reassign/reject observations, then refit.
5. Repeat until track assignments stabilize or the iteration budget is reached.

This is intentionally still stdlib-only and small enough to inspect.
"""

from __future__ import annotations

import math
import random
from collections import defaultdict
from dataclasses import dataclass
from typing import Optional

from unlabeled_orbit_breaker_demo import (
    MIN_TRACK_POINTS,
    STEPS,
    TEST_ORBITS,
    TRAIN_ORBITS,
    TRUE_DECAY,
    TRUE_GROWTH,
    TRUE_LINEAR,
    TRUE_QUADRATIC,
    Fit,
    Observation,
    Track,
    evaluate_method,
    fit_model,
    generate_true_orbits,
    group_by_step,
    least_squares,
    observe_unlabeled,
    reconstruct_tracks,
    segmentation_report,
    true_label_tracks,
)


MAX_EM_ITERS = 5
REASSIGN_GATE = 0.72
MIN_EM_TRACK_POINTS = max(8, MIN_TRACK_POINTS - 2)


@dataclass(frozen=True)
class OrbitParams:
    mode1_amp: float
    mode2_amp: float
    offset: float


@dataclass(frozen=True)
class IterationReport:
    iteration: int
    accepted_tracks: int
    accepted_points: int
    purity: float
    coverage: float
    outlier_leakage: float
    fit_rmse: float
    growth_error: float
    decay_error: float
    linear_error: float
    quadratic_error: float
    changed_points: int


def trim_tracks(tracks: list[Track], count: int) -> list[Track]:
    ranked = sorted(
        tracks,
        key=lambda track: (len(track.points), -track.points[0].step),
        reverse=True,
    )
    return ranked[:count]


def track_signature(track: Track) -> tuple[tuple[int, Optional[int], float], ...]:
    return tuple(
        (point.step, point.true_orbit, round(point.value, 6))
        for point in sorted(track.points, key=lambda observation: (observation.step, observation.value))
    )


def assignment_signature(tracks: list[Track]) -> set[tuple[tuple[int, Optional[int], float], ...]]:
    return {track_signature(track) for track in tracks}


def extract_orbit_params(tracks: list[Track], fit: Fit) -> list[OrbitParams]:
    coefficients, _sse = least_squares(tracks, fit.growth, fit.decay)
    params: list[OrbitParams] = []

    for track_index in range(len(tracks)):
        base = 2 + 3 * track_index
        params.append(
            OrbitParams(
                mode1_amp=coefficients[base],
                mode2_amp=coefficients[base + 1],
                offset=coefficients[base + 2],
            )
        )

    return params


def predict_value(fit: Fit, params: OrbitParams, step: int) -> float:
    carrier = fit.linear * step + fit.quadratic * step * step
    mode1 = params.mode1_amp * (fit.growth**step)
    mode2 = params.mode2_amp * (fit.decay**step)
    return mode1 + mode2 + params.offset + carrier


def reassign_tracks(observations: list[Observation], tracks: list[Track], fit: Fit) -> list[Track]:
    params = extract_orbit_params(tracks, fit)
    by_step = group_by_step(observations)
    new_points: list[list[Observation]] = [[] for _ in tracks]

    for step in range(STEPS + 1):
        current = by_step.get(step, [])
        candidates: list[tuple[float, int, int]] = []

        for track_index, orbit_params in enumerate(params):
            predicted = predict_value(fit, orbit_params, step)
            for observation_index, observation in enumerate(current):
                cost = abs(observation.value - predicted)
                if cost <= REASSIGN_GATE:
                    candidates.append((cost, track_index, observation_index))

        assigned_tracks: set[int] = set()
        assigned_observations: set[int] = set()

        for _cost, track_index, observation_index in sorted(candidates):
            if track_index in assigned_tracks or observation_index in assigned_observations:
                continue
            new_points[track_index].append(current[observation_index])
            assigned_tracks.add(track_index)
            assigned_observations.add(observation_index)

    reassigned = []
    for points in new_points:
        points.sort(key=lambda observation: observation.step)
        if len(points) >= MIN_EM_TRACK_POINTS:
            reassigned.append(Track(points=points))

    return trim_tracks(reassigned, TRAIN_ORBITS)


def report_iteration(
    iteration: int,
    tracks: list[Track],
    observations: list[Observation],
    fit: Fit,
    changed_points: int,
) -> IterationReport:
    report = segmentation_report(tracks, observations)
    return IterationReport(
        iteration=iteration,
        accepted_tracks=report.accepted_tracks,
        accepted_points=report.accepted_points,
        purity=report.purity,
        coverage=report.coverage,
        outlier_leakage=report.outlier_leakage,
        fit_rmse=fit.fit_rmse,
        growth_error=abs(fit.growth - TRUE_GROWTH),
        decay_error=abs(fit.decay - TRUE_DECAY),
        linear_error=abs(fit.linear - TRUE_LINEAR),
        quadratic_error=abs(fit.quadratic - TRUE_QUADRATIC),
        changed_points=changed_points,
    )


def signature_delta(before: set[tuple[tuple[int, Optional[int], float], ...]], after: list[Track]) -> int:
    after_signature = assignment_signature(after)
    if before == after_signature:
        return 0

    before_points = {point for track in before for point in track}
    after_points = {point for track in after_signature for point in track}
    return len(before_points.symmetric_difference(after_points))


def joint_fit(observations: list[Observation]) -> tuple[list[Track], Fit, list[IterationReport]]:
    tracks = trim_tracks(reconstruct_tracks(observations), TRAIN_ORBITS)
    fit = fit_model(tracks)
    history = [report_iteration(0, tracks, observations, fit, changed_points=0)]

    for iteration in range(1, MAX_EM_ITERS + 1):
        before_signature = assignment_signature(tracks)
        reassigned = reassign_tracks(observations, tracks, fit)
        if len(reassigned) < 3:
            break

        changed_points = signature_delta(before_signature, reassigned)
        tracks = reassigned
        fit = fit_model(tracks)
        history.append(report_iteration(iteration, tracks, observations, fit, changed_points))

        if changed_points == 0:
            break

    return tracks, fit, history


def print_history(history: list[IterationReport]) -> None:
    print("joint assignment/fitting iterations")
    print(
        f"{'iter':>4} {'tracks':>6} {'points':>6} {'purity':>8} {'cover':>8} "
        f"{'outlier':>8} {'fit rmse':>9} {'g err':>9} {'d err':>9} {'lin err':>9} {'quad err':>9} {'changed':>8}"
    )
    print("-" * 114)
    for row in history:
        print(
            f"{row.iteration:>4} "
            f"{row.accepted_tracks:>6} "
            f"{row.accepted_points:>6} "
            f"{row.purity:>8.3f} "
            f"{row.coverage:>8.3f} "
            f"{row.outlier_leakage:>8.3f} "
            f"{row.fit_rmse:>9.5f} "
            f"{row.growth_error:>9.5f} "
            f"{row.decay_error:>9.5f} "
            f"{row.linear_error:>9.5f} "
            f"{row.quadratic_error:>9.5f} "
            f"{row.changed_points:>8}"
        )


def print_recovery_table(rows: list[tuple[str, float, float, float, float]]) -> None:
    print("held-out two-mode recovery")
    print(f"{'method':<15} {'mode1 rmse':>12} {'mode2 rmse':>12} {'target rmse':>12} {'target max':>12}")
    print("-" * 79)
    for name, mode1_rmse, mode2_rmse, target_rmse, target_max in rows:
        print(
            f"{name:<15} "
            f"{mode1_rmse:>12.6g} "
            f"{mode2_rmse:>12.6g} "
            f"{target_rmse:>12.6g} "
            f"{target_max:>12.6g}"
        )


def main() -> None:
    rng = random.Random(20260601)
    train_orbits = generate_true_orbits(TRAIN_ORBITS, rng)
    observations = observe_unlabeled(train_orbits, rng)

    greedy_tracks = trim_tracks(reconstruct_tracks(observations), TRAIN_ORBITS)
    greedy_fit = fit_model(greedy_tracks)
    joint_tracks, joint_model, history = joint_fit(observations)
    label_fit = fit_model(true_label_tracks(observations))

    test_orbits = generate_true_orbits(TEST_ORBITS, rng)
    test_values = [
        [orbit.observed(step, rng) for step in range(STEPS + 1)]
        for orbit in test_orbits
    ]

    raw = evaluate_method("raw", test_orbits, test_values, joint_model.growth, joint_model.decay, 0.0, 0.0)
    greedy = evaluate_method(
        "greedy corr",
        test_orbits,
        test_values,
        greedy_fit.growth,
        greedy_fit.decay,
        greedy_fit.linear,
        greedy_fit.quadratic,
    )
    joint = evaluate_method(
        "joint corr",
        test_orbits,
        test_values,
        joint_model.growth,
        joint_model.decay,
        joint_model.linear,
        joint_model.quadratic,
    )
    label_known = evaluate_method(
        "label-fit corr",
        test_orbits,
        test_values,
        label_fit.growth,
        label_fit.decay,
        label_fit.linear,
        label_fit.quadratic,
    )
    true_law = evaluate_method(
        "true-law corr",
        test_orbits,
        test_values,
        TRUE_GROWTH,
        TRUE_DECAY,
        TRUE_LINEAR,
        TRUE_QUADRATIC,
    )

    print("Joint orbit association + cocycle/spectral fitting demo")
    print(
        "Model: y[j,n] = A[j]*lambda1^n + C[j]*lambda2^n "
        "+ B[j] + d1*n + d2*n^2 + noise"
    )
    print(f"training orbits: {TRAIN_ORBITS}, held-out orbits: {TEST_ORBITS}, steps: {STEPS}")
    print()
    print_history(history)
    print()
    print("final learned global law")
    print(f"  true growth lambda:    {TRUE_GROWTH:.6f}")
    print(f"  joint growth lambda:   {joint_model.growth:.6f}")
    print(f"  true decay lambda:     {TRUE_DECAY:.6f}")
    print(f"  joint decay lambda:    {joint_model.decay:.6f}")
    print(f"  true linear carrier:   {TRUE_LINEAR:.6f}")
    print(f"  joint linear carrier:  {joint_model.linear:.6f}")
    print(f"  true quadratic carrier:{TRUE_QUADRATIC: .6f}")
    print(f"  joint quadratic:       {joint_model.quadratic: .6f}")
    print()
    print_recovery_table(
        [
            (raw.name, raw.mode1_rmse, raw.mode2_rmse, raw.target_rmse, raw.target_max_error),
            (greedy.name, greedy.mode1_rmse, greedy.mode2_rmse, greedy.target_rmse, greedy.target_max_error),
            (joint.name, joint.mode1_rmse, joint.mode2_rmse, joint.target_rmse, joint.target_max_error),
            (
                label_known.name,
                label_known.mode1_rmse,
                label_known.mode2_rmse,
                label_known.target_rmse,
                label_known.target_max_error,
            ),
            (true_law.name, true_law.mode1_rmse, true_law.mode2_rmse, true_law.target_rmse, true_law.target_max_error),
        ]
    )
    print()
    print(f"joint correction gain over raw target RMSE: {raw.target_rmse / joint.target_rmse:.2f}x")
    print(f"joint correction gain over greedy target RMSE: {greedy.target_rmse / joint.target_rmse:.2f}x")
    print(f"joint/label-fit target RMSE ratio: {joint.target_rmse / label_known.target_rmse:.3f}x")


if __name__ == "__main__":
    main()
