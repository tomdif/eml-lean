#!/usr/bin/env python3
"""Learn the cocycle and eigenvalue, then extract held-out targets.

This is the next step after `cocycle_extraction_demo.py`. There, the extractor
was handed the eigenvalue and cocycle. Here it must estimate them from noisy
training orbits.

For each orbit j and symmetry step n, the observation is

    y[j,n] = A[j] * lambda^n + B[j] + n * delta + noise.

The spectral amplitude A[j] and carrier offset B[j] are local to each orbit.
The eigenvalue lambda and cocycle drift delta are global. For a candidate
lambda, the rest is a linear least-squares problem. We profile over lambda,
recover delta, and then evaluate target extraction on held-out orbits:

    raw       = (y[n+1] - y[n]) / (lambda - 1)
    corrected = (y[n+1] - y[n] - delta) / (lambda - 1)
"""

from __future__ import annotations

import math
import random
from dataclasses import dataclass


TRUE_LAMBDA = 1.28
TRUE_DELTA = 0.42
NOISE_STD = 0.04
STEPS = 12
TRAIN_ORBITS = 8
TEST_ORBITS = 5


@dataclass(frozen=True)
class Orbit:
    amplitude: float
    offset: float
    observations: list[float]

    def target(self, step: int) -> float:
        return self.amplitude * (TRUE_LAMBDA**step)


@dataclass(frozen=True)
class Fit:
    eigenvalue: float
    cocycle: float
    fit_rmse: float
    coefficients: list[float]


@dataclass(frozen=True)
class ExtractionMetrics:
    raw_rmse: float
    corrected_rmse: float
    oracle_rmse: float
    raw_max_error: float
    corrected_max_error: float
    oracle_max_error: float

    @property
    def gain(self) -> float:
        return self.raw_rmse / self.corrected_rmse


def generate_orbits(count: int, rng: random.Random) -> list[Orbit]:
    orbits: list[Orbit] = []

    for _ in range(count):
        sign = -1.0 if rng.random() < 0.25 else 1.0
        amplitude = sign * rng.uniform(0.55, 1.75)
        offset = rng.uniform(-1.2, 1.2)
        observations = []

        for step in range(STEPS + 1):
            target = amplitude * (TRUE_LAMBDA**step)
            carrier = offset + step * TRUE_DELTA
            observations.append(target + carrier + rng.gauss(0.0, NOISE_STD))

        orbits.append(Orbit(amplitude=amplitude, offset=offset, observations=observations))

    return orbits


def solve_linear_system(matrix: list[list[float]], vector: list[float]) -> list[float]:
    n = len(vector)
    augmented = [row[:] + [rhs] for row, rhs in zip(matrix, vector)]

    for col in range(n):
        pivot = max(range(col, n), key=lambda row: abs(augmented[row][col]))
        if abs(augmented[pivot][col]) < 1e-12:
            raise ValueError("singular least-squares normal matrix")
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


def least_squares(orbits: list[Orbit], eigenvalue: float) -> tuple[list[float], float]:
    param_count = 1 + 2 * len(orbits)
    xtx = [[0.0 for _ in range(param_count)] for _ in range(param_count)]
    xty = [0.0 for _ in range(param_count)]
    rows: list[tuple[list[float], float]] = []

    for orbit_index, orbit in enumerate(orbits):
        amplitude_col = 1 + 2 * orbit_index
        offset_col = amplitude_col + 1

        for step, observed in enumerate(orbit.observations):
            row = [0.0 for _ in range(param_count)]
            row[0] = float(step)
            row[amplitude_col] = eigenvalue**step
            row[offset_col] = 1.0
            rows.append((row, observed))

            for i, value_i in enumerate(row):
                if value_i == 0.0:
                    continue
                xty[i] += value_i * observed
                for j, value_j in enumerate(row):
                    if value_j != 0.0:
                        xtx[i][j] += value_i * value_j

    coefficients = solve_linear_system(xtx, xty)
    squared_error = 0.0

    for row, observed in rows:
        predicted = sum(value * coefficients[i] for i, value in enumerate(row))
        squared_error += (predicted - observed) ** 2

    return coefficients, squared_error


def fit_model(orbits: list[Orbit]) -> Fit:
    best_eigenvalue = 0.0
    best_coefficients: list[float] = []
    best_sse = math.inf

    def scan(lo: float, hi: float, count: int) -> None:
        nonlocal best_eigenvalue, best_coefficients, best_sse
        for index in range(count):
            eigenvalue = lo + (hi - lo) * index / (count - 1)
            coefficients, sse = least_squares(orbits, eigenvalue)
            if sse < best_sse:
                best_eigenvalue = eigenvalue
                best_coefficients = coefficients
                best_sse = sse

    scan(1.05, 1.55, 251)
    scan(max(1.001, best_eigenvalue - 0.02), best_eigenvalue + 0.02, 401)
    scan(max(1.001, best_eigenvalue - 0.004), best_eigenvalue + 0.004, 401)

    observation_count = len(orbits) * (STEPS + 1)
    return Fit(
        eigenvalue=best_eigenvalue,
        cocycle=best_coefficients[0],
        fit_rmse=math.sqrt(best_sse / observation_count),
        coefficients=best_coefficients,
    )


def rmse_and_max(errors: list[float]) -> tuple[float, float]:
    return math.sqrt(sum(error * error for error in errors) / len(errors)), max(errors)


def evaluate_extraction(orbits: list[Orbit], fit: Fit) -> ExtractionMetrics:
    raw_errors: list[float] = []
    corrected_errors: list[float] = []
    oracle_errors: list[float] = []

    learned_denominator = fit.eigenvalue - 1.0
    true_denominator = TRUE_LAMBDA - 1.0

    for orbit in orbits:
        for step in range(STEPS):
            difference = orbit.observations[step + 1] - orbit.observations[step]
            expected = orbit.target(step)

            raw = difference / learned_denominator
            corrected = (difference - fit.cocycle) / learned_denominator
            oracle = (difference - TRUE_DELTA) / true_denominator

            raw_errors.append(abs(raw - expected))
            corrected_errors.append(abs(corrected - expected))
            oracle_errors.append(abs(oracle - expected))

    raw_rmse, raw_max = rmse_and_max(raw_errors)
    corrected_rmse, corrected_max = rmse_and_max(corrected_errors)
    oracle_rmse, oracle_max = rmse_and_max(oracle_errors)

    return ExtractionMetrics(
        raw_rmse=raw_rmse,
        corrected_rmse=corrected_rmse,
        oracle_rmse=oracle_rmse,
        raw_max_error=raw_max,
        corrected_max_error=corrected_max,
        oracle_max_error=oracle_max,
    )


def main() -> None:
    rng = random.Random(20260601)
    train = generate_orbits(TRAIN_ORBITS, rng)
    test = generate_orbits(TEST_ORBITS, rng)
    fit = fit_model(train)
    metrics = evaluate_extraction(test, fit)

    print("Learned cocycle/eigenvalue extraction demo")
    print("Model: y[j,n] = A[j] * lambda^n + B[j] + n * delta + noise")
    print(f"training orbits: {TRAIN_ORBITS}, held-out orbits: {TEST_ORBITS}, steps: {STEPS}")
    print(f"noise std: {NOISE_STD:.3f}")
    print()
    print("learned global law")
    print(f"  true lambda:   {TRUE_LAMBDA:.6f}")
    print(f"  learned lambda:{fit.eigenvalue: .6f}")
    print(f"  lambda error:  {abs(fit.eigenvalue - TRUE_LAMBDA):.6f}")
    print(f"  true cocycle:  {TRUE_DELTA:.6f}")
    print(f"  learned cocycle:{fit.cocycle: .6f}")
    print(f"  cocycle error: {abs(fit.cocycle - TRUE_DELTA):.6f}")
    print(f"  train fit rmse:{fit.fit_rmse: .6f}")
    print()
    print("held-out adjacent-step target recovery")
    print(f"{'method':<14} {'rmse':>12} {'max error':>12}")
    print("-" * 40)
    print(f"{'raw':<14} {metrics.raw_rmse:>12.6g} {metrics.raw_max_error:>12.6g}")
    print(
        f"{'learned corr':<14} "
        f"{metrics.corrected_rmse:>12.6g} {metrics.corrected_max_error:>12.6g}"
    )
    print(f"{'oracle corr':<14} {metrics.oracle_rmse:>12.6g} {metrics.oracle_max_error:>12.6g}")
    print()
    print(f"learned correction gain over raw: {metrics.gain:.1f}x")


if __name__ == "__main__":
    main()
