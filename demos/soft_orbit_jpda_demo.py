#!/usr/bin/env python3
"""Soft-assignment orbit association plus cocycle/spectral fitting.

This is the next version after `joint_orbit_em_demo.py`. The hard EM demo
reassigned each observation to at most one orbit. Here every observation carries
responsibilities across orbit hypotheses, plus an implicit outlier bucket. The
global spectral/cocycle law is fit by weighted least squares.

It is a small JPDA-like experiment:

    E-step: soft responsibilities from residuals under the current law.
    M-step: weighted fit of lambda1, lambda2, d1, d2 and per-orbit amplitudes.

The goal is to see whether fractional association can recover the weak
decaying mode that hard assignment tended to collapse.
"""

from __future__ import annotations

import math
import random
from collections import Counter
from dataclasses import dataclass
from typing import Optional

from joint_orbit_em_demo import joint_fit, trim_tracks
from unlabeled_orbit_breaker_demo import (
    MIN_TRACK_POINTS,
    NOISE_STD,
    STEPS,
    TEST_ORBITS,
    TRAIN_ORBITS,
    TRUE_DECAY,
    TRUE_GROWTH,
    TRUE_LINEAR,
    TRUE_QUADRATIC,
    Fit,
    MethodMetrics,
    Observation,
    Track,
    evaluate_method,
    fit_model,
    generate_true_orbits,
    least_squares,
    observe_unlabeled,
    reconstruct_tracks,
    true_label_tracks,
)


SOFT_ITERS = 6
RESPONSIBILITY_FLOOR = 1e-5
OUTLIER_SCORE = 0.035
ACCEPTANCE_THRESHOLD = 0.45
MIN_SOFT_TRACK_POINTS = max(8, MIN_TRACK_POINTS - 2)
ANNEAL_SIGMAS = [0.95, 0.75, 0.60, 0.48, 0.40, 0.34]
MIN_DECAY = 0.62
MAX_DECAY = 0.94


@dataclass(frozen=True)
class OrbitParams:
    mode1_amp: float
    mode2_amp: float
    offset: float


@dataclass(frozen=True)
class SoftFit:
    fit: Fit
    params: list[OrbitParams]
    coefficients: list[float]


@dataclass(frozen=True)
class SoftReport:
    iteration: int
    sigma: float
    purity: float
    coverage: float
    outlier_leakage: float
    mean_confidence: float
    fit_rmse: float
    growth_error: float
    decay_error: float
    linear_error: float
    quadratic_error: float
    changed_labels: int


Responsibilities = list[list[float]]


def solve_linear_system(matrix: list[list[float]], vector: list[float]) -> list[float]:
    n = len(vector)
    augmented = [row[:] + [rhs] for row, rhs in zip(matrix, vector)]

    for col in range(n):
        pivot = max(range(col, n), key=lambda row: abs(augmented[row][col]))
        if abs(augmented[pivot][col]) < 1e-12:
            raise ValueError("singular weighted normal matrix")
        augmented[col], augmented[pivot] = augmented[pivot], augmented[col]

        scale = augmented[col][col]
        for k in range(col, n + 1):
            augmented[col][k] /= scale

        for row in range(n):
            if row == col:
                continue
            factor = augmented[row][col]
            if factor == 0.0:
                continue
            for k in range(col, n + 1):
                augmented[row][k] -= factor * augmented[col][k]

    return [augmented[row][n] for row in range(n)]


def params_from_coefficients(coefficients: list[float], orbit_count: int) -> list[OrbitParams]:
    params = []
    for orbit_index in range(orbit_count):
        base = 2 + 3 * orbit_index
        params.append(
            OrbitParams(
                mode1_amp=coefficients[base],
                mode2_amp=coefficients[base + 1],
                offset=coefficients[base + 2],
            )
        )
    return params


def predict_value(fit: Fit, params: OrbitParams, step: int) -> float:
    mode1 = params.mode1_amp * (fit.growth**step)
    mode2 = params.mode2_amp * (fit.decay**step)
    carrier = fit.linear * step + fit.quadratic * step * step
    return mode1 + mode2 + params.offset + carrier


def initial_soft_fit(tracks: list[Track]) -> SoftFit:
    fit = fit_model(tracks)
    coefficients, _sse = least_squares(tracks, fit.growth, fit.decay)
    return SoftFit(
        fit=fit,
        params=params_from_coefficients(coefficients, len(tracks)),
        coefficients=coefficients,
    )


def expectation_step(observations: list[Observation], soft_fit: SoftFit, sigma: float) -> Responsibilities:
    responsibilities: Responsibilities = []
    variance = sigma * sigma

    for observation in observations:
        scores = []
        for params in soft_fit.params:
            residual = observation.value - predict_value(soft_fit.fit, params, observation.step)
            score = math.exp(-0.5 * residual * residual / variance)
            scores.append(max(RESPONSIBILITY_FLOOR, score))

        total = sum(scores) + OUTLIER_SCORE
        responsibilities.append([score / total for score in scores])

    return responsibilities


def weighted_least_squares(
    observations: list[Observation],
    responsibilities: Responsibilities,
    growth: float,
    decay: float,
    orbit_count: int,
) -> tuple[list[float], float, float]:
    param_count = 2 + 3 * orbit_count
    xtx = [[0.0 for _ in range(param_count)] for _ in range(param_count)]
    xty = [0.0 for _ in range(param_count)]
    weighted_sse = 0.0
    total_weight = 0.0
    retained_rows: list[tuple[float, list[float], float]] = []

    for observation, weights in zip(observations, responsibilities):
        step = observation.step
        step_float = float(step)
        growth_pow = growth**step
        decay_pow = decay**step

        for orbit_index, weight in enumerate(weights):
            if weight < 0.002:
                continue

            row = [0.0 for _ in range(param_count)]
            row[0] = step_float
            row[1] = step_float * step_float
            base = 2 + 3 * orbit_index
            row[base] = growth_pow
            row[base + 1] = decay_pow
            row[base + 2] = 1.0
            retained_rows.append((weight, row, observation.value))

            total_weight += weight
            for i, value_i in enumerate(row):
                if value_i == 0.0:
                    continue
                xty[i] += weight * value_i * observation.value
                for j, value_j in enumerate(row):
                    if value_j != 0.0:
                        xtx[i][j] += weight * value_i * value_j

    for i in range(param_count):
        xtx[i][i] += 1e-8

    coefficients = solve_linear_system(xtx, xty)

    for weight, row, observed in retained_rows:
        predicted = sum(value * coefficients[i] for i, value in enumerate(row))
        weighted_sse += weight * (predicted - observed) ** 2

    return coefficients, weighted_sse, total_weight


def weighted_fit(
    observations: list[Observation],
    responsibilities: Responsibilities,
    orbit_count: int,
    center: Optional[tuple[float, float]] = None,
) -> SoftFit:
    best_growth = 0.0
    best_decay = 0.0
    best_coefficients: list[float] = []
    best_sse = math.inf
    best_weight = 0.0

    def scan(
        growth_lo: float,
        growth_hi: float,
        growth_count: int,
        decay_lo: float,
        decay_hi: float,
        decay_count: int,
    ) -> None:
        nonlocal best_growth, best_decay, best_coefficients, best_sse, best_weight
        for growth_index in range(growth_count):
            growth = growth_lo + (growth_hi - growth_lo) * growth_index / (growth_count - 1)
            for decay_index in range(decay_count):
                decay = decay_lo + (decay_hi - decay_lo) * decay_index / (decay_count - 1)
                coefficients, sse, total_weight = weighted_least_squares(
                    observations,
                    responsibilities,
                    growth,
                    decay,
                    orbit_count,
                )
                if sse < best_sse:
                    best_growth = growth
                    best_decay = decay
                    best_coefficients = coefficients
                    best_sse = sse
                    best_weight = total_weight

    if center is None:
        scan(1.08, 1.30, 21, MIN_DECAY, MAX_DECAY, 21)
    else:
        growth, decay = center
        scan(
            max(1.001, growth - 0.035),
            growth + 0.035,
            21,
            max(MIN_DECAY, decay - 0.055),
            min(MAX_DECAY, decay + 0.055),
            21,
        )

    scan(
        max(1.001, best_growth - 0.012),
        best_growth + 0.012,
        19,
        max(MIN_DECAY, best_decay - 0.018),
        min(MAX_DECAY, best_decay + 0.018),
        19,
    )

    fit = Fit(
        growth=best_growth,
        decay=best_decay,
        linear=best_coefficients[0],
        quadratic=best_coefficients[1],
        fit_rmse=math.sqrt(best_sse / max(best_weight, 1e-12)),
    )
    return SoftFit(
        fit=fit,
        params=params_from_coefficients(best_coefficients, orbit_count),
        coefficients=best_coefficients,
    )


def hard_labels(responsibilities: Responsibilities) -> list[Optional[int]]:
    labels: list[Optional[int]] = []
    for weights in responsibilities:
        best_index = max(range(len(weights)), key=lambda index: weights[index])
        if weights[best_index] < ACCEPTANCE_THRESHOLD:
            labels.append(None)
        else:
            labels.append(best_index)
    return labels


def soft_segmentation_metrics(
    observations: list[Observation],
    responsibilities: Responsibilities,
) -> tuple[float, float, float, float]:
    labels = hard_labels(responsibilities)
    true_points = sum(1 for observation in observations if observation.true_orbit is not None)
    accepted = [(observation, label) for observation, label in zip(observations, labels) if label is not None]
    accepted_true = [(observation, label) for observation, label in accepted if observation.true_orbit is not None]
    accepted_outliers = len(accepted) - len(accepted_true)

    majority_true = 0
    by_label: dict[int, list[int]] = {}
    for observation, label in accepted_true:
        assert label is not None
        by_label.setdefault(label, []).append(observation.true_orbit)

    for orbit_ids in by_label.values():
        majority_true += Counter(orbit_ids).most_common(1)[0][1]

    confidences = [max(weights) for weights in responsibilities]
    purity = majority_true / len(accepted_true) if accepted_true else 0.0
    coverage = len(accepted_true) / true_points if true_points else 0.0
    outlier_leakage = accepted_outliers / len(accepted) if accepted else 0.0
    mean_confidence = sum(confidences) / len(confidences)
    return purity, coverage, outlier_leakage, mean_confidence


def changed_label_count(previous: Optional[list[Optional[int]]], current: list[Optional[int]]) -> int:
    if previous is None:
        return 0
    return sum(1 for a, b in zip(previous, current) if a != b)


def run_soft_em(observations: list[Observation], initial_tracks: list[Track]) -> tuple[SoftFit, list[SoftReport]]:
    soft_fit = initial_soft_fit(initial_tracks)
    responsibilities = expectation_step(observations, soft_fit, ANNEAL_SIGMAS[0])
    previous_labels: Optional[list[Optional[int]]] = None
    history: list[SoftReport] = []

    for iteration in range(SOFT_ITERS):
        sigma = ANNEAL_SIGMAS[min(iteration, len(ANNEAL_SIGMAS) - 1)]
        center = (soft_fit.fit.growth, soft_fit.fit.decay)
        soft_fit = weighted_fit(
            observations,
            responsibilities,
            len(initial_tracks),
            center=center,
        )
        responsibilities = expectation_step(observations, soft_fit, sigma)
        labels = hard_labels(responsibilities)
        changed = changed_label_count(previous_labels, labels)
        previous_labels = labels

        purity, coverage, outlier_leakage, mean_confidence = soft_segmentation_metrics(
            observations,
            responsibilities,
        )
        history.append(
            SoftReport(
                iteration=iteration + 1,
                sigma=sigma,
                purity=purity,
                coverage=coverage,
                outlier_leakage=outlier_leakage,
                mean_confidence=mean_confidence,
                fit_rmse=soft_fit.fit.fit_rmse,
                growth_error=abs(soft_fit.fit.growth - TRUE_GROWTH),
                decay_error=abs(soft_fit.fit.decay - TRUE_DECAY),
                linear_error=abs(soft_fit.fit.linear - TRUE_LINEAR),
                quadratic_error=abs(soft_fit.fit.quadratic - TRUE_QUADRATIC),
                changed_labels=changed,
            )
        )

        if changed == 0 and iteration >= 2:
            break

    return soft_fit, history


def print_history(history: list[SoftReport]) -> None:
    print("soft assignment/fitting iterations")
    print(
        f"{'iter':>4} {'sigma':>7} {'purity':>8} {'cover':>8} {'outlier':>8} "
        f"{'conf':>8} {'fit rmse':>9} {'g err':>9} {'d err':>9} "
        f"{'lin err':>9} {'quad err':>9} {'changed':>8}"
    )
    print("-" * 114)
    for row in history:
        print(
            f"{row.iteration:>4} "
            f"{row.sigma:>7.3f} "
            f"{row.purity:>8.3f} "
            f"{row.coverage:>8.3f} "
            f"{row.outlier_leakage:>8.3f} "
            f"{row.mean_confidence:>8.3f} "
            f"{row.fit_rmse:>9.5f} "
            f"{row.growth_error:>9.5f} "
            f"{row.decay_error:>9.5f} "
            f"{row.linear_error:>9.5f} "
            f"{row.quadratic_error:>9.5f} "
            f"{row.changed_labels:>8}"
        )


def print_recovery_table(rows: list[MethodMetrics]) -> None:
    print("held-out two-mode recovery")
    print(f"{'method':<15} {'mode1 rmse':>12} {'mode2 rmse':>12} {'target rmse':>12} {'target max':>12}")
    print("-" * 79)
    for metrics in rows:
        print(
            f"{metrics.name:<15} "
            f"{metrics.mode1_rmse:>12.6g} "
            f"{metrics.mode2_rmse:>12.6g} "
            f"{metrics.target_rmse:>12.6g} "
            f"{metrics.target_max_error:>12.6g}"
        )


def main() -> None:
    rng = random.Random(20260601)
    train_orbits = generate_true_orbits(TRAIN_ORBITS, rng)
    observations = observe_unlabeled(train_orbits, rng)
    greedy_tracks = trim_tracks(reconstruct_tracks(observations), TRAIN_ORBITS)
    greedy_fit = fit_model(greedy_tracks)
    _joint_tracks, joint_model, _joint_history = joint_fit(observations)
    soft_fit, soft_history = run_soft_em(observations, greedy_tracks)
    label_fit = fit_model(true_label_tracks(observations))

    test_orbits = generate_true_orbits(TEST_ORBITS, rng)
    test_values = [
        [orbit.observed(step, rng) for step in range(STEPS + 1)]
        for orbit in test_orbits
    ]

    raw = evaluate_method("raw", test_orbits, test_values, soft_fit.fit.growth, soft_fit.fit.decay, 0.0, 0.0)
    greedy = evaluate_method(
        "greedy corr",
        test_orbits,
        test_values,
        greedy_fit.growth,
        greedy_fit.decay,
        greedy_fit.linear,
        greedy_fit.quadratic,
    )
    hard_em = evaluate_method(
        "hard-EM corr",
        test_orbits,
        test_values,
        joint_model.growth,
        joint_model.decay,
        joint_model.linear,
        joint_model.quadratic,
    )
    soft = evaluate_method(
        "soft corr",
        test_orbits,
        test_values,
        soft_fit.fit.growth,
        soft_fit.fit.decay,
        soft_fit.fit.linear,
        soft_fit.fit.quadratic,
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

    print("Soft JPDA-style orbit association + cocycle/spectral fitting demo")
    print(
        "Model: y[j,n] = A[j]*lambda1^n + C[j]*lambda2^n "
        "+ B[j] + d1*n + d2*n^2 + noise"
    )
    print(
        f"training orbits: {TRAIN_ORBITS}, held-out orbits: {TEST_ORBITS}, "
        f"steps: {STEPS}, noise std: {NOISE_STD:.3f}"
    )
    print()
    print_history(soft_history)
    print()
    print("final learned global law")
    print(f"  true growth lambda:    {TRUE_GROWTH:.6f}")
    print(f"  soft growth lambda:    {soft_fit.fit.growth:.6f}")
    print(f"  true decay lambda:     {TRUE_DECAY:.6f}")
    print(f"  soft decay lambda:     {soft_fit.fit.decay:.6f}")
    print(f"  true linear carrier:   {TRUE_LINEAR:.6f}")
    print(f"  soft linear carrier:   {soft_fit.fit.linear:.6f}")
    print(f"  true quadratic carrier:{TRUE_QUADRATIC: .6f}")
    print(f"  soft quadratic:        {soft_fit.fit.quadratic: .6f}")
    print()
    print_recovery_table([raw, greedy, hard_em, soft, label_known, true_law])
    print()
    print(f"soft correction gain over raw target RMSE: {raw.target_rmse / soft.target_rmse:.2f}x")
    print(f"soft correction gain over hard-EM target RMSE: {hard_em.target_rmse / soft.target_rmse:.2f}x")
    print(f"soft/label-fit target RMSE ratio: {soft.target_rmse / label_known.target_rmse:.3f}x")


if __name__ == "__main__":
    main()
