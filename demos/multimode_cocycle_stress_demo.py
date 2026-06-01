#!/usr/bin/env python3
"""Stress test: learn two spectral modes and a nonlinear cocycle carrier.

This is deliberately harder than the learned one-mode demo:

    y[j,n] = A[j] * lambda1^n + C[j] * lambda2^n
             + B[j] + d1*n + d2*n^2 + noise

The hidden target has two spectral components. The carrier is quadratic in the
orbit parameter, so the one-step carrier cocycle is not constant:

    carrier(n+1) - carrier(n) = d1 + d2*(2*n + 1).

From noisy training orbits, the script learns the two global eigenvalues and
the two global carrier parameters. On held-out orbits it uses the learned
cocycle to remove the carrier difference, then applies a two-mode spectral
projection to recover both hidden target components.
"""

from __future__ import annotations

import math
import random
from dataclasses import dataclass


TRUE_GROWTH = 1.24
TRUE_DECAY = 0.76
TRUE_LINEAR = 1.1
TRUE_QUADRATIC = -0.055
NOISE_STD = 0.025
STEPS = 16
TRAIN_ORBITS = 10
TEST_ORBITS = 6


@dataclass(frozen=True)
class Orbit:
    growth_amp: float
    decay_amp: float
    offset: float
    observations: list[float]

    def mode1(self, step: int) -> float:
        return self.growth_amp * (TRUE_GROWTH**step)

    def mode2(self, step: int) -> float:
        return self.decay_amp * (TRUE_DECAY**step)

    def target(self, step: int) -> float:
        return self.mode1(step) + self.mode2(step)


@dataclass(frozen=True)
class Fit:
    growth: float
    decay: float
    linear: float
    quadratic: float
    fit_rmse: float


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


def generate_orbits(count: int, rng: random.Random) -> list[Orbit]:
    orbits: list[Orbit] = []

    for _ in range(count):
        growth_amp = signed_uniform(rng, 0.65, 1.55)
        decay_amp = signed_uniform(rng, 0.7, 1.8)
        offset = rng.uniform(-1.4, 1.4)
        observations: list[float] = []

        for step in range(STEPS + 1):
            target = growth_amp * (TRUE_GROWTH**step) + decay_amp * (TRUE_DECAY**step)
            carrier = offset + TRUE_LINEAR * step + TRUE_QUADRATIC * step * step
            observations.append(target + carrier + rng.gauss(0.0, NOISE_STD))

        orbits.append(
            Orbit(
                growth_amp=growth_amp,
                decay_amp=decay_amp,
                offset=offset,
                observations=observations,
            )
        )

    return orbits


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


def least_squares(orbits: list[Orbit], growth: float, decay: float) -> tuple[list[float], float]:
    param_count = 2 + 3 * len(orbits)
    xtx = [[0.0 for _ in range(param_count)] for _ in range(param_count)]
    xty = [0.0 for _ in range(param_count)]
    rows: list[tuple[list[float], float]] = []

    for orbit_index, orbit in enumerate(orbits):
        mode1_col = 2 + 3 * orbit_index
        mode2_col = mode1_col + 1
        offset_col = mode1_col + 2

        for step, observed in enumerate(orbit.observations):
            row = [0.0 for _ in range(param_count)]
            row[0] = float(step)
            row[1] = float(step * step)
            row[mode1_col] = growth**step
            row[mode2_col] = decay**step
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
                coefficients, sse = least_squares(orbits, growth, decay)
                if sse < best_sse:
                    best_growth = growth
                    best_decay = decay
                    best_coefficients = coefficients
                    best_sse = sse

    scan(1.08, 1.38, 45, 0.58, 0.96, 45)
    scan(
        max(1.001, best_growth - 0.03),
        best_growth + 0.03,
        41,
        max(0.05, best_decay - 0.03),
        min(0.999, best_decay + 0.03),
        41,
    )
    scan(
        max(1.001, best_growth - 0.006),
        best_growth + 0.006,
        41,
        max(0.05, best_decay - 0.006),
        min(0.999, best_decay + 0.006),
        41,
    )
    scan(
        max(1.001, best_growth - 0.0015),
        best_growth + 0.0015,
        31,
        max(0.05, best_decay - 0.0015),
        min(0.999, best_decay + 0.0015),
        31,
    )

    observation_count = len(orbits) * (STEPS + 1)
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
    observations: list[float],
    step: int,
    growth: float,
    decay: float,
    linear: float,
    quadratic: float,
) -> tuple[float, float]:
    s0 = observations[step + 1] - observations[step]
    s1 = observations[step + 2] - observations[step + 1]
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
    orbits: list[Orbit],
    growth: float,
    decay: float,
    linear: float,
    quadratic: float,
) -> MethodMetrics:
    mode1_errors: list[float] = []
    mode2_errors: list[float] = []
    target_errors: list[float] = []

    for orbit in orbits:
        for step in range(STEPS - 1):
            mode1, mode2 = project_modes(
                orbit.observations,
                step,
                growth,
                decay,
                linear,
                quadratic,
            )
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
    train = generate_orbits(TRAIN_ORBITS, rng)
    test = generate_orbits(TEST_ORBITS, rng)
    fit = fit_model(train)

    raw = evaluate_method("raw", test, fit.growth, fit.decay, 0.0, 0.0)
    learned = evaluate_method(
        "learned corr",
        test,
        fit.growth,
        fit.decay,
        fit.linear,
        fit.quadratic,
    )
    oracle = evaluate_method(
        "oracle corr",
        test,
        TRUE_GROWTH,
        TRUE_DECAY,
        TRUE_LINEAR,
        TRUE_QUADRATIC,
    )

    print("Multimode nonlinear-cocycle stress demo")
    print(
        "Model: y[j,n] = A[j]*lambda1^n + C[j]*lambda2^n "
        "+ B[j] + d1*n + d2*n^2 + noise"
    )
    print(f"training orbits: {TRAIN_ORBITS}, held-out orbits: {TEST_ORBITS}, steps: {STEPS}")
    print(f"noise std: {NOISE_STD:.3f}")
    print()
    print("learned global law")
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
    print("held-out two-mode spectral recovery")
    print(f"{'method':<14} {'mode1 rmse':>12} {'mode2 rmse':>12} {'target rmse':>12} {'target max':>12}")
    print("-" * 78)
    for metrics in [raw, learned, oracle]:
        print(
            f"{metrics.name:<14} "
            f"{metrics.mode1_rmse:>12.6g} "
            f"{metrics.mode2_rmse:>12.6g} "
            f"{metrics.target_rmse:>12.6g} "
            f"{metrics.target_max_error:>12.6g}"
        )
    print()
    print(f"learned correction gain over raw target RMSE: {raw.target_rmse / learned.target_rmse:.1f}x")
    print(f"learned/oracle target RMSE ratio: {learned.target_rmse / oracle.target_rmse:.3f}x")


if __name__ == "__main__":
    main()
