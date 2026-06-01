#!/usr/bin/env python3
"""Breaker test: infer orbit labels, then learn cocycle/spectral structure.

Earlier demos assumed that each training sequence already came grouped as an
orbit. This script removes that convenience. It generates noisy observations
from several hidden orbits, drops some observations, injects outliers, shuffles
the resulting point cloud, reconstructs approximate tracks, and only then fits
the shared spectral/cocycle law.

Hidden law:

    y[j,n] = A[j]*lambda1^n + C[j]*lambda2^n
             + B[j] + d1*n + d2*n^2 + noise

The carrier has a non-constant one-step cocycle:

    carrier(n+1) - carrier(n) = d1 + d2*(2*n + 1).
"""

from __future__ import annotations

import math
import random
from collections import Counter, defaultdict
from dataclasses import dataclass
from statistics import median
from typing import Optional


TRUE_GROWTH = 1.18
TRUE_DECAY = 0.80
TRUE_LINEAR = 0.85
TRUE_QUADRATIC = -0.024
NOISE_STD = 0.025
STEPS = 16
TRAIN_ORBITS = 8
TEST_ORBITS = 5
MISSING_PROBABILITY = 0.12
OUTLIER_PROBABILITY = 0.75
MIN_TRACK_POINTS = 10
MAX_TRACK_GAP = 3


@dataclass(frozen=True)
class Observation:
    step: int
    value: float
    true_orbit: Optional[int]


@dataclass(frozen=True)
class TrueOrbit:
    growth_amp: float
    decay_amp: float
    offset: float

    def mode1(self, step: int) -> float:
        return self.growth_amp * (TRUE_GROWTH**step)

    def mode2(self, step: int) -> float:
        return self.decay_amp * (TRUE_DECAY**step)

    def target(self, step: int) -> float:
        return self.mode1(step) + self.mode2(step)

    def observed(self, step: int, rng: random.Random) -> float:
        carrier = self.offset + TRUE_LINEAR * step + TRUE_QUADRATIC * step * step
        return self.target(step) + carrier + rng.gauss(0.0, NOISE_STD)


@dataclass
class Track:
    points: list[Observation]

    @property
    def last(self) -> Observation:
        return self.points[-1]

    def predict(self, step: int, fallback_drift: float) -> float:
        if len(self.points) >= 2:
            prev = self.points[-2]
            last = self.points[-1]
            slope = (last.value - prev.value) / (last.step - prev.step)
            return last.value + slope * (step - last.step)
        return self.last.value + fallback_drift * (step - self.last.step)


@dataclass(frozen=True)
class Fit:
    growth: float
    decay: float
    linear: float
    quadratic: float
    fit_rmse: float


@dataclass(frozen=True)
class SegmentationReport:
    accepted_tracks: int
    total_points: int
    accepted_points: int
    purity: float
    coverage: float
    outlier_leakage: float


@dataclass(frozen=True)
class MethodMetrics:
    name: str
    mode1_rmse: float
    mode2_rmse: float
    target_rmse: float
    target_max_error: float


def signed_uniform(rng: random.Random, lo: float, hi: float) -> float:
    sign = -1.0 if rng.random() < 0.35 else 1.0
    return sign * rng.uniform(lo, hi)


def generate_true_orbits(count: int, rng: random.Random) -> list[TrueOrbit]:
    orbits: list[TrueOrbit] = []
    center = (count - 1) / 2.0

    for orbit_id in range(count):
        growth_amp = signed_uniform(rng, 0.45, 1.05)
        decay_amp = signed_uniform(rng, 0.65, 1.65)
        offset = (orbit_id - center) * 1.35 + rng.uniform(-0.28, 0.28)
        orbits.append(TrueOrbit(growth_amp=growth_amp, decay_amp=decay_amp, offset=offset))

    return orbits


def observe_unlabeled(orbits: list[TrueOrbit], rng: random.Random) -> list[Observation]:
    observations: list[Observation] = []
    values_by_step: dict[int, list[float]] = defaultdict(list)

    for orbit_id, orbit in enumerate(orbits):
        for step in range(STEPS + 1):
            if rng.random() < MISSING_PROBABILITY:
                continue
            value = orbit.observed(step, rng)
            values_by_step[step].append(value)
            observations.append(Observation(step=step, value=value, true_orbit=orbit_id))

    global_values = [observation.value for observation in observations]
    low = min(global_values) - 2.5
    high = max(global_values) + 2.5

    for step in range(STEPS + 1):
        if rng.random() < OUTLIER_PROBABILITY:
            local_values = values_by_step.get(step, global_values)
            local_low = min(local_values) - 2.0
            local_high = max(local_values) + 2.0
            if rng.random() < 0.7:
                value = rng.uniform(local_low, local_high)
            else:
                value = rng.uniform(low, high)
            observations.append(Observation(step=step, value=value, true_orbit=None))

    rng.shuffle(observations)
    return observations


def group_by_step(observations: list[Observation]) -> dict[int, list[Observation]]:
    by_step: dict[int, list[Observation]] = defaultdict(list)
    for observation in observations:
        by_step[observation.step].append(observation)
    for step in by_step:
        by_step[step].sort(key=lambda observation: observation.value)
    return by_step


def estimate_fallback_drift(by_step: dict[int, list[Observation]]) -> float:
    centers: dict[int, float] = {}
    for step, observations in by_step.items():
        centers[step] = median(observation.value for observation in observations)

    drifts = []
    for step in range(STEPS):
        if step in centers and step + 1 in centers:
            drifts.append(centers[step + 1] - centers[step])

    return median(drifts) if drifts else 0.0


def reconstruct_tracks(observations: list[Observation]) -> list[Track]:
    by_step = group_by_step(observations)
    fallback_drift = estimate_fallback_drift(by_step)
    tracks: list[Track] = []
    assignment_gate = 1.05

    for step in range(STEPS + 1):
        current = by_step.get(step, [])
        candidates: list[tuple[float, int, int]] = []

        for track_index, track in enumerate(tracks):
            gap = step - track.last.step
            if gap <= 0 or gap > MAX_TRACK_GAP:
                continue
            predicted = track.predict(step, fallback_drift)
            for observation_index, observation in enumerate(current):
                cost = abs(observation.value - predicted)
                gate = assignment_gate + 0.20 * (gap - 1)
                if cost <= gate:
                    candidates.append((cost, track_index, observation_index))

        assigned_tracks: set[int] = set()
        assigned_observations: set[int] = set()

        for _cost, track_index, observation_index in sorted(candidates):
            if track_index in assigned_tracks or observation_index in assigned_observations:
                continue
            tracks[track_index].points.append(current[observation_index])
            assigned_tracks.add(track_index)
            assigned_observations.add(observation_index)

        for observation_index, observation in enumerate(current):
            if observation_index not in assigned_observations:
                tracks.append(Track(points=[observation]))

    return [track for track in tracks if len(track.points) >= MIN_TRACK_POINTS]


def true_label_tracks(observations: list[Observation]) -> list[Track]:
    by_orbit: dict[int, list[Observation]] = defaultdict(list)
    for observation in observations:
        if observation.true_orbit is not None:
            by_orbit[observation.true_orbit].append(observation)

    tracks = []
    for points in by_orbit.values():
        points.sort(key=lambda observation: observation.step)
        if len(points) >= MIN_TRACK_POINTS:
            tracks.append(Track(points=points))
    return tracks


def segmentation_report(tracks: list[Track], observations: list[Observation]) -> SegmentationReport:
    true_points = sum(1 for observation in observations if observation.true_orbit is not None)
    accepted_points = sum(len(track.points) for track in tracks)
    accepted_true = 0
    majority_true = 0
    accepted_outliers = 0

    for track in tracks:
        labels = [point.true_orbit for point in track.points if point.true_orbit is not None]
        accepted_true += len(labels)
        accepted_outliers += len(track.points) - len(labels)
        if labels:
            majority_true += Counter(labels).most_common(1)[0][1]

    purity = majority_true / accepted_true if accepted_true else 0.0
    coverage = accepted_true / true_points if true_points else 0.0
    outlier_leakage = accepted_outliers / accepted_points if accepted_points else 0.0

    return SegmentationReport(
        accepted_tracks=len(tracks),
        total_points=len(observations),
        accepted_points=accepted_points,
        purity=purity,
        coverage=coverage,
        outlier_leakage=outlier_leakage,
    )


def solve_linear_system(matrix: list[list[float]], vector: list[float]) -> list[float]:
    n = len(vector)
    augmented = [row[:] + [rhs] for row, rhs in zip(matrix, vector)]

    for col in range(n):
        pivot = max(range(col, n), key=lambda row: abs(augmented[row][col]))
        if abs(augmented[pivot][col]) < 1e-12:
            raise ValueError("singular normal matrix")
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


def least_squares(tracks: list[Track], growth: float, decay: float) -> tuple[list[float], float]:
    param_count = 2 + 3 * len(tracks)
    xtx = [[0.0 for _ in range(param_count)] for _ in range(param_count)]
    xty = [0.0 for _ in range(param_count)]
    rows: list[tuple[list[float], float]] = []

    for track_index, track in enumerate(tracks):
        mode1_col = 2 + 3 * track_index
        mode2_col = mode1_col + 1
        offset_col = mode1_col + 2

        for observation in track.points:
            step = observation.step
            row = [0.0 for _ in range(param_count)]
            row[0] = float(step)
            row[1] = float(step * step)
            row[mode1_col] = growth**step
            row[mode2_col] = decay**step
            row[offset_col] = 1.0
            rows.append((row, observation.value))

            for i, value_i in enumerate(row):
                if value_i == 0.0:
                    continue
                xty[i] += value_i * observation.value
                for j, value_j in enumerate(row):
                    if value_j != 0.0:
                        xtx[i][j] += value_i * value_j

    coefficients = solve_linear_system(xtx, xty)
    squared_error = 0.0

    for row, observed in rows:
        predicted = sum(value * coefficients[i] for i, value in enumerate(row))
        squared_error += (predicted - observed) ** 2

    return coefficients, squared_error


def fit_model(tracks: list[Track]) -> Fit:
    best_growth = 0.0
    best_decay = 0.0
    best_coefficients: list[float] = []
    best_sse = math.inf

    def scan(
        growth_lo: float,
        growth_hi: float,
        growth_count: int,
        decay_lo: float,
        decay_hi: float,
        decay_count: int,
    ) -> None:
        nonlocal best_growth, best_decay, best_coefficients, best_sse
        for growth_index in range(growth_count):
            growth = growth_lo + (growth_hi - growth_lo) * growth_index / (growth_count - 1)
            for decay_index in range(decay_count):
                decay = decay_lo + (decay_hi - decay_lo) * decay_index / (decay_count - 1)
                coefficients, sse = least_squares(tracks, growth, decay)
                if sse < best_sse:
                    best_growth = growth
                    best_decay = decay
                    best_coefficients = coefficients
                    best_sse = sse

    scan(1.08, 1.30, 27, 0.62, 0.94, 27)
    scan(
        max(1.001, best_growth - 0.025),
        best_growth + 0.025,
        27,
        max(0.05, best_decay - 0.025),
        min(0.999, best_decay + 0.025),
        27,
    )
    scan(
        max(1.001, best_growth - 0.006),
        best_growth + 0.006,
        25,
        max(0.05, best_decay - 0.006),
        min(0.999, best_decay + 0.006),
        25,
    )

    observation_count = sum(len(track.points) for track in tracks)
    return Fit(
        growth=best_growth,
        decay=best_decay,
        linear=best_coefficients[0],
        quadratic=best_coefficients[1],
        fit_rmse=math.sqrt(best_sse / observation_count),
    )


def carrier_cocycle(step: int, linear: float, quadratic: float) -> float:
    return linear + quadratic * (2 * step + 1)


def project_modes(
    values: list[float],
    step: int,
    growth: float,
    decay: float,
    linear: float,
    quadratic: float,
) -> tuple[float, float]:
    s0 = values[step + 1] - values[step]
    s1 = values[step + 2] - values[step + 1]
    s0 -= carrier_cocycle(step, linear, quadratic)
    s1 -= carrier_cocycle(step + 1, linear, quadratic)

    growth_delta = growth - 1.0
    decay_delta = decay - 1.0
    spectral_gap = growth - decay

    mode1 = (s1 - decay * s0) / (growth_delta * spectral_gap)
    mode2 = (growth * s0 - s1) / (decay_delta * spectral_gap)
    return mode1, mode2


def rmse(values: list[float]) -> float:
    return math.sqrt(sum(value * value for value in values) / len(values))


def evaluate_method(
    name: str,
    orbits: list[TrueOrbit],
    observed_values: list[list[float]],
    growth: float,
    decay: float,
    linear: float,
    quadratic: float,
) -> MethodMetrics:
    mode1_errors: list[float] = []
    mode2_errors: list[float] = []
    target_errors: list[float] = []

    for orbit, values in zip(orbits, observed_values):
        for step in range(STEPS - 1):
            mode1, mode2 = project_modes(values, step, growth, decay, linear, quadratic)
            target = mode1 + mode2
            mode1_errors.append(abs(mode1 - orbit.mode1(step)))
            mode2_errors.append(abs(mode2 - orbit.mode2(step)))
            target_errors.append(abs(target - orbit.target(step)))

    return MethodMetrics(
        name=name,
        mode1_rmse=rmse(mode1_errors),
        mode2_rmse=rmse(mode2_errors),
        target_rmse=rmse(target_errors),
        target_max_error=max(target_errors),
    )


def main() -> None:
    rng = random.Random(20260601)
    train_orbits = generate_true_orbits(TRAIN_ORBITS, rng)
    observations = observe_unlabeled(train_orbits, rng)
    tracks = reconstruct_tracks(observations)

    if len(tracks) < 3:
        raise RuntimeError("too few tracks reconstructed for a meaningful fit")

    report = segmentation_report(tracks, observations)
    fit = fit_model(tracks)
    label_fit = fit_model(true_label_tracks(observations))

    test_orbits = generate_true_orbits(TEST_ORBITS, rng)
    test_values = [
        [orbit.observed(step, rng) for step in range(STEPS + 1)]
        for orbit in test_orbits
    ]
    raw = evaluate_method("raw", test_orbits, test_values, fit.growth, fit.decay, 0.0, 0.0)
    learned = evaluate_method(
        "unlabeled corr",
        test_orbits,
        test_values,
        fit.growth,
        fit.decay,
        fit.linear,
        fit.quadratic,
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
    oracle = evaluate_method(
        "true-law corr",
        test_orbits,
        test_values,
        TRUE_GROWTH,
        TRUE_DECAY,
        TRUE_LINEAR,
        TRUE_QUADRATIC,
    )

    print("Unlabeled-orbit breaker demo")
    print(
        "Model: y[j,n] = A[j]*lambda1^n + C[j]*lambda2^n "
        "+ B[j] + d1*n + d2*n^2 + noise"
    )
    print(
        f"training orbits: {TRAIN_ORBITS}, held-out orbits: {TEST_ORBITS}, "
        f"steps: {STEPS}, noise std: {NOISE_STD:.3f}"
    )
    print(
        f"missing probability: {MISSING_PROBABILITY:.2f}, "
        f"outlier probability per step: {OUTLIER_PROBABILITY:.2f}"
    )
    print()
    print("unlabeled track reconstruction")
    print(f"  input points:       {report.total_points}")
    print(f"  accepted tracks:    {report.accepted_tracks}")
    print(f"  accepted points:    {report.accepted_points}")
    print(f"  track purity:       {report.purity:.3f}")
    print(f"  true-point coverage:{report.coverage: .3f}")
    print(f"  outlier leakage:    {report.outlier_leakage:.3f}")
    print()
    print("learned global law from reconstructed tracks")
    print(f"  true growth lambda:    {TRUE_GROWTH:.6f}")
    print(f"  learned growth lambda: {fit.growth:.6f}")
    print(f"  growth lambda error:   {abs(fit.growth - TRUE_GROWTH):.6f}")
    print(f"  true decay lambda:     {TRUE_DECAY:.6f}")
    print(f"  learned decay lambda:  {fit.decay:.6f}")
    print(f"  decay lambda error:    {abs(fit.decay - TRUE_DECAY):.6f}")
    print(f"  true linear carrier:   {TRUE_LINEAR:.6f}")
    print(f"  learned linear carrier:{fit.linear: .6f}")
    print(f"  linear error:          {abs(fit.linear - TRUE_LINEAR):.6f}")
    print(f"  true quadratic carrier:{TRUE_QUADRATIC: .6f}")
    print(f"  learned quadratic:     {fit.quadratic: .6f}")
    print(f"  quadratic error:       {abs(fit.quadratic - TRUE_QUADRATIC):.6f}")
    print(f"  train fit rmse:        {fit.fit_rmse:.6f}")
    print()
    print("label-known sanity fit on the same noisy/missing points")
    print(f"  growth lambda error:   {abs(label_fit.growth - TRUE_GROWTH):.6f}")
    print(f"  decay lambda error:    {abs(label_fit.decay - TRUE_DECAY):.6f}")
    print(f"  linear carrier error:  {abs(label_fit.linear - TRUE_LINEAR):.6f}")
    print(f"  quadratic error:       {abs(label_fit.quadratic - TRUE_QUADRATIC):.6f}")
    print(f"  train fit rmse:        {label_fit.fit_rmse:.6f}")
    print()
    print("held-out two-mode recovery")
    print(f"{'method':<14} {'mode1 rmse':>12} {'mode2 rmse':>12} {'target rmse':>12} {'target max':>12}")
    print("-" * 78)
    for metrics in [raw, learned, label_known, oracle]:
        print(
            f"{metrics.name:<14} "
            f"{metrics.mode1_rmse:>12.6g} "
            f"{metrics.mode2_rmse:>12.6g} "
            f"{metrics.target_rmse:>12.6g} "
            f"{metrics.target_max_error:>12.6g}"
        )
    print()
    print(f"learned correction gain over raw target RMSE: {raw.target_rmse / learned.target_rmse:.1f}x")
    print(f"unlabeled/label-fit target RMSE ratio: {learned.target_rmse / label_known.target_rmse:.3f}x")
    print(f"unlabeled/true-law target RMSE ratio: {learned.target_rmse / oracle.target_rmse:.3f}x")


if __name__ == "__main__":
    main()
