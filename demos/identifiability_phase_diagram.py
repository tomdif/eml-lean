#!/usr/bin/env python3
"""Identifiability sweep for cocycle/spectral extraction.

The unlabeled demos exposed a specific failure mode: the growing mode and
quadratic carrier can be learned, while a weak decaying mode collapses or gets
absorbed into offsets/carrier terms. This script runs a small phase diagram over
that failure.

For each regime it compares:

* label-known fit: same noisy/missing observations, but true orbit IDs restored.
* greedy unlabeled fit: reconstructed tracks, no prior.
* prior unlabeled fit: same reconstructed tracks, weak stability prior on the
  global eigenvalues, especially the decaying mode.

The goal is to distinguish association failure, prior-fixable weak modes, and
genuine underidentifiability.
"""

from __future__ import annotations

import math
import random
from collections import Counter, defaultdict
from dataclasses import dataclass
from statistics import median
from typing import Optional


BASE_SEED = 20260601


@dataclass(frozen=True)
class Config:
    name: str
    steps: int = 16
    train_orbits: int = 8
    test_orbits: int = 5
    growth: float = 1.18
    decay: float = 0.80
    linear: float = 0.85
    quadratic: float = -0.024
    noise: float = 0.025
    missing: float = 0.12
    outlier: float = 0.75
    growth_amp: tuple[float, float] = (0.45, 1.05)
    decay_amp: tuple[float, float] = (0.65, 1.65)
    offset_spacing: float = 1.35
    prior_decay_center: float = 0.80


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
class Prior:
    growth_center: float
    decay_center: float
    growth_scale: float = 0.10
    decay_scale: float = 0.14
    weight: float = 0.006

    def penalty(self, growth: float, decay: float) -> float:
        growth_term = ((growth - self.growth_center) / self.growth_scale) ** 2
        decay_term = ((decay - self.decay_center) / self.decay_scale) ** 2
        return self.weight * (0.25 * growth_term + decay_term)


@dataclass(frozen=True)
class Segmentation:
    purity: float
    coverage: float
    outlier_leakage: float
    tracks: int
    points: int


@dataclass(frozen=True)
class CaseResult:
    name: str
    purity: float
    coverage: float
    outliers: float
    label_decay_error: float
    greedy_decay_error: float
    prior_decay_error: float
    label_target_rmse: float
    greedy_target_rmse: float
    prior_target_rmse: float
    verdict: str


def signed_uniform(rng: random.Random, lo: float, hi: float) -> float:
    sign = -1.0 if rng.random() < 0.35 else 1.0
    return sign * rng.uniform(lo, hi)


def mode1(orbit: TrueOrbit, cfg: Config, step: int) -> float:
    return orbit.growth_amp * (cfg.growth**step)


def mode2(orbit: TrueOrbit, cfg: Config, step: int) -> float:
    return orbit.decay_amp * (cfg.decay**step)


def target(orbit: TrueOrbit, cfg: Config, step: int) -> float:
    return mode1(orbit, cfg, step) + mode2(orbit, cfg, step)


def observed_value(orbit: TrueOrbit, cfg: Config, step: int, rng: random.Random) -> float:
    carrier = orbit.offset + cfg.linear * step + cfg.quadratic * step * step
    return target(orbit, cfg, step) + carrier + rng.gauss(0.0, cfg.noise)


def generate_orbits(cfg: Config, rng: random.Random) -> list[TrueOrbit]:
    center = (cfg.train_orbits - 1) / 2.0
    orbits: list[TrueOrbit] = []

    for orbit_id in range(cfg.train_orbits):
        growth_amp = signed_uniform(rng, cfg.growth_amp[0], cfg.growth_amp[1])
        decay_amp = signed_uniform(rng, cfg.decay_amp[0], cfg.decay_amp[1])
        offset = (orbit_id - center) * cfg.offset_spacing + rng.uniform(-0.28, 0.28)
        orbits.append(TrueOrbit(growth_amp=growth_amp, decay_amp=decay_amp, offset=offset))

    return orbits


def observe_unlabeled(orbits: list[TrueOrbit], cfg: Config, rng: random.Random) -> list[Observation]:
    observations: list[Observation] = []
    values_by_step: dict[int, list[float]] = defaultdict(list)

    for orbit_id, orbit in enumerate(orbits):
        for step in range(cfg.steps + 1):
            if rng.random() < cfg.missing:
                continue
            value = observed_value(orbit, cfg, step, rng)
            values_by_step[step].append(value)
            observations.append(Observation(step=step, value=value, true_orbit=orbit_id))

    global_values = [observation.value for observation in observations]
    low = min(global_values) - 2.5
    high = max(global_values) + 2.5

    for step in range(cfg.steps + 1):
        if rng.random() < cfg.outlier:
            local_values = values_by_step.get(step, global_values)
            if rng.random() < 0.7:
                value = rng.uniform(min(local_values) - 2.0, max(local_values) + 2.0)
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


def estimate_fallback_drift(by_step: dict[int, list[Observation]], cfg: Config) -> float:
    centers = {
        step: median(observation.value for observation in observations)
        for step, observations in by_step.items()
    }
    drifts = [
        centers[step + 1] - centers[step]
        for step in range(cfg.steps)
        if step in centers and step + 1 in centers
    ]
    return median(drifts) if drifts else 0.0


def reconstruct_tracks(observations: list[Observation], cfg: Config) -> list[Track]:
    by_step = group_by_step(observations)
    fallback_drift = estimate_fallback_drift(by_step, cfg)
    tracks: list[Track] = []
    min_points = max(8, int(0.62 * (cfg.steps + 1)))

    for step in range(cfg.steps + 1):
        current = by_step.get(step, [])
        candidates: list[tuple[float, int, int]] = []

        for track_index, track in enumerate(tracks):
            gap = step - track.last.step
            if gap <= 0 or gap > 3:
                continue
            predicted = track.predict(step, fallback_drift)
            gate = 1.05 + 0.20 * (gap - 1)
            for observation_index, observation in enumerate(current):
                cost = abs(observation.value - predicted)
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

    ranked = [track for track in tracks if len(track.points) >= min_points]
    ranked.sort(key=lambda track: len(track.points), reverse=True)
    return ranked[: cfg.train_orbits]


def true_label_tracks(observations: list[Observation], cfg: Config) -> list[Track]:
    by_orbit: dict[int, list[Observation]] = defaultdict(list)
    min_points = max(8, int(0.62 * (cfg.steps + 1)))

    for observation in observations:
        if observation.true_orbit is not None:
            by_orbit[observation.true_orbit].append(observation)

    tracks = []
    for points in by_orbit.values():
        points.sort(key=lambda observation: observation.step)
        if len(points) >= min_points:
            tracks.append(Track(points=points))
    return tracks


def segmentation(tracks: list[Track], observations: list[Observation]) -> Segmentation:
    true_points = sum(1 for observation in observations if observation.true_orbit is not None)
    accepted_points = sum(len(track.points) for track in tracks)
    accepted_true = 0
    majority_true = 0
    outliers = 0

    for track in tracks:
        labels = [point.true_orbit for point in track.points if point.true_orbit is not None]
        accepted_true += len(labels)
        outliers += len(track.points) - len(labels)
        if labels:
            majority_true += Counter(labels).most_common(1)[0][1]

    return Segmentation(
        purity=majority_true / accepted_true if accepted_true else 0.0,
        coverage=accepted_true / true_points if true_points else 0.0,
        outlier_leakage=outliers / accepted_points if accepted_points else 0.0,
        tracks=len(tracks),
        points=accepted_points,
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


def least_squares(tracks: list[Track], growth: float, decay: float) -> tuple[list[float], float, int]:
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

    for i in range(param_count):
        xtx[i][i] += 1e-10

    coefficients = solve_linear_system(xtx, xty)
    sse = 0.0
    for row, observed in rows:
        predicted = sum(value * coefficients[i] for i, value in enumerate(row))
        sse += (predicted - observed) ** 2

    return coefficients, sse, len(rows)


def fit_model(tracks: list[Track], cfg: Config, prior: Optional[Prior] = None) -> Fit:
    if len(tracks) < 3:
        raise ValueError("need at least three tracks to fit")

    best_growth = 0.0
    best_decay = 0.0
    best_coefficients: list[float] = []
    best_sse = math.inf
    best_count = 1
    best_score = math.inf

    def scan(growth_lo: float, growth_hi: float, growth_count: int,
             decay_lo: float, decay_hi: float, decay_count: int) -> None:
        nonlocal best_growth, best_decay, best_coefficients, best_sse, best_count, best_score
        for growth_index in range(growth_count):
            growth = growth_lo + (growth_hi - growth_lo) * growth_index / (growth_count - 1)
            for decay_index in range(decay_count):
                decay = decay_lo + (decay_hi - decay_lo) * decay_index / (decay_count - 1)
                coefficients, sse, count = least_squares(tracks, growth, decay)
                score = sse / max(count, 1)
                if prior is not None:
                    score += prior.penalty(growth, decay)
                if score < best_score:
                    best_growth = growth
                    best_decay = decay
                    best_coefficients = coefficients
                    best_sse = sse
                    best_count = count
                    best_score = score

    scan(1.06, 1.32, 17, 0.55, 0.97, 17)
    scan(max(1.001, best_growth - 0.035), best_growth + 0.035, 15,
         max(0.05, best_decay - 0.055), min(0.999, best_decay + 0.055), 15)
    scan(max(1.001, best_growth - 0.010), best_growth + 0.010, 13,
         max(0.05, best_decay - 0.018), min(0.999, best_decay + 0.018), 13)

    return Fit(
        growth=best_growth,
        decay=best_decay,
        linear=best_coefficients[0],
        quadratic=best_coefficients[1],
        fit_rmse=math.sqrt(best_sse / max(best_count, 1)),
    )


def carrier_cocycle(step: int, linear: float, quadratic: float) -> float:
    return linear + quadratic * (2 * step + 1)


def project_modes(values: list[float], step: int, fit: Fit) -> tuple[float, float]:
    s0 = values[step + 1] - values[step]
    s1 = values[step + 2] - values[step + 1]
    s0 -= carrier_cocycle(step, fit.linear, fit.quadratic)
    s1 -= carrier_cocycle(step + 1, fit.linear, fit.quadratic)

    growth_delta = fit.growth - 1.0
    decay_delta = fit.decay - 1.0
    spectral_gap = fit.growth - fit.decay

    mode1_est = (s1 - fit.decay * s0) / (growth_delta * spectral_gap)
    mode2_est = (fit.growth * s0 - s1) / (decay_delta * spectral_gap)
    return mode1_est, mode2_est


def evaluate_target_rmse(fit: Fit, cfg: Config, rng: random.Random) -> float:
    test_cfg = Config(**{**cfg.__dict__, "train_orbits": cfg.test_orbits})
    orbits = generate_orbits(test_cfg, rng)
    errors: list[float] = []

    for orbit in orbits:
        values = [observed_value(orbit, cfg, step, rng) for step in range(cfg.steps + 1)]
        for step in range(cfg.steps - 1):
            mode1_est, mode2_est = project_modes(values, step, fit)
            errors.append(abs(mode1_est + mode2_est - target(orbit, cfg, step)))

    return math.sqrt(sum(error * error for error in errors) / len(errors))


def verdict(label_decay_error: float, greedy_decay_error: float, prior_decay_error: float,
            greedy_rmse: float, prior_rmse: float) -> str:
    if label_decay_error > 0.08:
        return "underidentified even with labels"
    if prior_rmse > 5.0 and greedy_rmse > 5.0:
        return "projection unstable"
    if prior_rmse > 1.10 * greedy_rmse and prior_decay_error < greedy_decay_error:
        return "prior improves law, hurts RMSE"
    if greedy_decay_error > 0.08 and prior_decay_error < 0.04 and prior_rmse <= 1.10 * greedy_rmse:
        return "prior fixes weak mode"
    if greedy_decay_error > 0.08 and prior_decay_error < greedy_decay_error:
        return "prior helps, not solved"
    if greedy_decay_error > 0.08:
        return "association bottleneck"
    return "stable"


def run_case(cfg: Config, seed_offset: int) -> CaseResult:
    rng = random.Random(BASE_SEED + seed_offset)
    train_orbits = generate_orbits(cfg, rng)
    observations = observe_unlabeled(train_orbits, cfg, rng)
    greedy_tracks = reconstruct_tracks(observations, cfg)
    label_tracks = true_label_tracks(observations, cfg)
    seg = segmentation(greedy_tracks, observations)

    label_fit = fit_model(label_tracks, cfg)
    greedy_fit = fit_model(greedy_tracks, cfg)
    prior = Prior(growth_center=cfg.growth, decay_center=cfg.prior_decay_center)
    prior_fit = fit_model(greedy_tracks, cfg, prior=prior)

    eval_rng = random.Random(BASE_SEED + 10_000 + seed_offset)
    label_rmse = evaluate_target_rmse(label_fit, cfg, eval_rng)
    eval_rng = random.Random(BASE_SEED + 10_000 + seed_offset)
    greedy_rmse = evaluate_target_rmse(greedy_fit, cfg, eval_rng)
    eval_rng = random.Random(BASE_SEED + 10_000 + seed_offset)
    prior_rmse = evaluate_target_rmse(prior_fit, cfg, eval_rng)

    label_decay_error = abs(label_fit.decay - cfg.decay)
    greedy_decay_error = abs(greedy_fit.decay - cfg.decay)
    prior_decay_error = abs(prior_fit.decay - cfg.decay)

    return CaseResult(
        name=cfg.name,
        purity=seg.purity,
        coverage=seg.coverage,
        outliers=seg.outlier_leakage,
        label_decay_error=label_decay_error,
        greedy_decay_error=greedy_decay_error,
        prior_decay_error=prior_decay_error,
        label_target_rmse=label_rmse,
        greedy_target_rmse=greedy_rmse,
        prior_target_rmse=prior_rmse,
        verdict=verdict(label_decay_error, greedy_decay_error, prior_decay_error, greedy_rmse, prior_rmse),
    )


def print_results(results: list[CaseResult]) -> None:
    print("Identifiability phase diagram")
    print("Model: A*lambda1^n + C*lambda2^n + B + d1*n + d2*n^2 + noise")
    print("Prior: weak stability prior centered on the expected decay band")
    print()
    print(
        f"{'case':<18} {'pur':>5} {'cov':>5} {'out':>5} "
        f"{'label d':>8} {'greedy d':>8} {'prior d':>8} "
        f"{'label rmse':>10} {'greedy':>9} {'prior':>9}  verdict"
    )
    print("-" * 116)
    for result in results:
        print(
            f"{result.name:<18} "
            f"{result.purity:>5.2f} "
            f"{result.coverage:>5.2f} "
            f"{result.outliers:>5.2f} "
            f"{result.label_decay_error:>8.3f} "
            f"{result.greedy_decay_error:>8.3f} "
            f"{result.prior_decay_error:>8.3f} "
            f"{result.label_target_rmse:>10.3f} "
            f"{result.greedy_target_rmse:>9.3f} "
            f"{result.prior_target_rmse:>9.3f}  "
            f"{result.verdict}"
        )


def main() -> None:
    cases = [
        Config(name="baseline"),
        Config(name="strong decay", decay_amp=(1.3, 2.8)),
        Config(name="weak decay", decay_amp=(0.18, 0.55)),
        Config(name="long horizon", steps=24),
        Config(name="cleaner assoc", missing=0.04, outlier=0.20),
        Config(name="wide gap", decay=0.66, prior_decay_center=0.72),
        Config(name="near unit decay", decay=0.90, prior_decay_center=0.86),
    ]
    results = [run_case(cfg, index * 97) for index, cfg in enumerate(cases)]
    print_results(results)


if __name__ == "__main__":
    main()
