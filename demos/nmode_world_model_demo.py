#!/usr/bin/env python3
"""N-mode world-model style spectral/cocycle extraction demo.

This is a numerical companion to `EML/NModeExtraction.lean`.

The synthetic observation model is:

    y[j,t] = sum_m A[j,m] * lambda[m]^t
             + B[j] + c1*t + c2*t^2 + ... + noise.

The amplitudes and offsets are local to each orbit.  The eigenvalues and carrier
law are global.  This mimics a small world-model setting where observations mix
several latent dynamical factors with a shared sensor/context drift.

The extraction layer does what the Lean theorem formalizes:

1. Estimate the global spectral modes by a Prony/DMD-style shared recurrence.
2. Fit the shared carrier polynomial.
3. Subtract the shared carrier values while leaving each orbit's offset in
   place as a nuisance eigenvalue `1`.
4. Apply finite Lagrange shift-projector weights to isolate each latent mode
   while annihilating the offset mode.

The last two regimes are a breaker test: a cubic carrier is first mis-modeled as
quadratic, then modeled with the correct degree.
"""

from __future__ import annotations

import math
import random
from dataclasses import dataclass

import numpy as np
from scipy.optimize import minimize


BASE_SEED = 20260601
MODE_COUNT = 4


@dataclass(frozen=True)
class Regime:
    name: str
    eigenvalues: tuple[float, ...]
    bounds: tuple[tuple[float, float], ...]
    carrier: tuple[float, ...]
    model_degree: int
    noise: float
    steps: int = 26
    train_orbits: int = 16
    test_orbits: int = 6
    amplitude_lo: float = 0.35
    amplitude_hi: float = 1.35


@dataclass(frozen=True)
class Orbit:
    amplitudes: np.ndarray
    offset: float
    observations: np.ndarray
    eigenvalues: np.ndarray
    carrier: tuple[float, ...]

    def mode(self, mode_index: int, step: int) -> float:
        return float(self.amplitudes[mode_index] * self.eigenvalues[mode_index] ** step)

    def target(self, step: int) -> float:
        return float(sum(self.mode(mode_index, step) for mode_index in range(len(self.eigenvalues))))


@dataclass(frozen=True)
class MethodResult:
    name: str
    eigenvalues: np.ndarray
    carrier: np.ndarray
    mode_rmse: float
    target_rmse: float
    target_max: float


def signed_uniform(rng: random.Random, lo: float, hi: float) -> float:
    sign = -1.0 if rng.random() < 0.35 else 1.0
    return sign * rng.uniform(lo, hi)


def carrier_value(coefficients: tuple[float, ...] | np.ndarray, step: int) -> float:
    return float(sum(coefficients[degree - 1] * (step**degree) for degree in range(1, len(coefficients) + 1)))


def carrier_cocycle(coefficients: tuple[float, ...] | np.ndarray, step: int) -> float:
    return float(
        sum(
            coefficients[degree - 1] * ((step + 1) ** degree - step**degree)
            for degree in range(1, len(coefficients) + 1)
        )
    )


def generate_orbits(regime: Regime, count: int, rng: random.Random) -> list[Orbit]:
    eigenvalues = np.array(regime.eigenvalues, dtype=float)
    orbits: list[Orbit] = []

    for orbit_index in range(count):
        amplitudes = np.array(
            [
                signed_uniform(rng, regime.amplitude_lo, regime.amplitude_hi)
                for _ in regime.eigenvalues
            ],
            dtype=float,
        )
        offset = rng.uniform(-1.4, 1.4) + 0.05 * (orbit_index - count / 2)
        observations: list[float] = []

        for step in range(regime.steps + 1):
            target = float(sum(amplitudes[m] * eigenvalues[m] ** step for m in range(MODE_COUNT)))
            observed = target + offset + carrier_value(regime.carrier, step)
            observations.append(observed + rng.gauss(0.0, regime.noise))

        orbits.append(
            Orbit(
                amplitudes=amplitudes,
                offset=offset,
                observations=np.array(observations, dtype=float),
                eigenvalues=eigenvalues,
                carrier=regime.carrier,
            )
        )

    return orbits


def finite_difference(values: np.ndarray, order: int) -> np.ndarray:
    result = values.astype(float)
    for _ in range(order):
        result = np.diff(result)
    return result


def estimate_eigenvalues_prony(orbits: list[Orbit], mode_count: int, diff_order: int) -> np.ndarray:
    rows: list[np.ndarray] = []
    rhs: list[float] = []

    for orbit in orbits:
        values = finite_difference(orbit.observations, diff_order)
        for start in range(0, len(values) - mode_count):
            rows.append(values[start : start + mode_count])
            rhs.append(-values[start + mode_count])

    matrix = np.vstack(rows)
    vector = np.array(rhs)
    recurrence, *_ = np.linalg.lstsq(matrix, vector, rcond=None)

    polynomial = np.concatenate(([1.0], recurrence[::-1]))
    roots = np.roots(polynomial)
    roots = np.array([root.real if abs(root.imag) < 1e-7 else root for root in roots])
    return roots


def match_eigenvalues(true_eigenvalues: np.ndarray, estimated: np.ndarray) -> np.ndarray:
    remaining = list(estimated)
    ordered: list[complex] = []

    for true_value in true_eigenvalues:
        best_index = min(range(len(remaining)), key=lambda index: abs(remaining[index] - true_value))
        ordered.append(remaining.pop(best_index))

    return np.array(ordered)


def fit_carrier(orbits: list[Orbit], eigenvalues: np.ndarray, degree: int) -> np.ndarray:
    return fit_linear_model(orbits, eigenvalues, degree)[0]


def fit_linear_model(
    orbits: list[Orbit],
    eigenvalues: np.ndarray,
    degree: int,
) -> tuple[np.ndarray, float]:
    local_width = len(eigenvalues) + 1
    param_count = degree + local_width * len(orbits)
    rows: list[np.ndarray] = []
    values: list[float] = []

    for orbit_index, orbit in enumerate(orbits):
        base = degree + local_width * orbit_index
        offset_col = base + len(eigenvalues)

        for step, observed in enumerate(orbit.observations):
            row = np.zeros(param_count, dtype=complex)
            for d in range(1, degree + 1):
                row[d - 1] = step**d
            for mode_index, eigenvalue in enumerate(eigenvalues):
                row[base + mode_index] = eigenvalue**step
            row[offset_col] = 1.0
            rows.append(row)
            values.append(float(observed))

    coefficients, *_ = np.linalg.lstsq(np.vstack(rows), np.array(values, dtype=complex), rcond=None)
    residual = np.vstack(rows) @ coefficients - np.array(values, dtype=complex)
    sse = float(np.sum(np.square(np.abs(residual))))
    carrier = coefficients[:degree]
    return np.real_if_close(carrier, tol=1000).real.astype(float), sse


def fit_spectral_layer(orbits: list[Orbit], regime: Regime, initial: np.ndarray) -> tuple[np.ndarray, np.ndarray]:
    bounds = regime.bounds
    starts: list[np.ndarray] = []

    midpoint = np.array([(lo + hi) / 2.0 for lo, hi in bounds], dtype=float)
    clipped_initial = np.array(
        [
            min(max(float(np.real(value)), bounds[i][0]), bounds[i][1])
            for i, value in enumerate(initial)
        ],
        dtype=float,
    )
    starts.extend([clipped_initial, midpoint])

    def objective(raw: np.ndarray) -> float:
        eigs = np.array(raw, dtype=float)
        gap = min(abs(eigs[i] - eigs[j]) for i in range(len(eigs)) for j in range(i + 1, len(eigs)))
        if gap < 1e-3:
            return 1e12 + (1e-3 - gap) * 1e15
        _carrier, sse = fit_linear_model(orbits, eigs, regime.model_degree)
        return sse

    best_eigs = starts[0]
    best_sse = math.inf

    for start in starts:
        polish = minimize(
            objective,
            start,
            method="L-BFGS-B",
            bounds=bounds,
            options={"maxiter": 70, "ftol": 1e-12},
        )
        if polish.fun < best_sse:
            best_sse = float(polish.fun)
            best_eigs = np.array(polish.x, dtype=float)

    carrier = fit_carrier(orbits, best_eigs, regime.model_degree)
    return best_eigs, carrier


def projector_weights(eigenvalues: np.ndarray, target_index: int) -> np.ndarray:
    target = eigenvalues[target_index]
    other_roots = [eigenvalues[j] for j in range(len(eigenvalues)) if j != target_index]
    numerator = np.poly(other_roots)
    denominator = np.prod([target - root for root in other_roots])
    return numerator[::-1] / denominator


def project_modes(
    observations: np.ndarray,
    eigenvalues: np.ndarray,
    carrier_coefficients: np.ndarray,
    step: int,
) -> np.ndarray:
    full_eigenvalues = np.concatenate(([1.0], eigenvalues))
    corrected_values = np.array(
        [
            observations[step + r] - carrier_value(carrier_coefficients, step + r)
            for r in range(len(full_eigenvalues))
        ],
        dtype=complex,
    )

    extracted = []
    for mode_index, eigenvalue in enumerate(eigenvalues):
        weights = projector_weights(full_eigenvalues, mode_index + 1)
        extracted.append(np.dot(weights, corrected_values))

    return np.real_if_close(np.array(extracted), tol=1000)


def evaluate(
    name: str,
    test_orbits: list[Orbit],
    eigenvalues: np.ndarray,
    carrier_coefficients: np.ndarray,
) -> MethodResult:
    mode_errors: list[float] = []
    target_errors: list[float] = []

    for orbit in test_orbits:
        last_start = len(orbit.observations) - len(eigenvalues) - 1
        for step in range(last_start + 1):
            extracted = project_modes(orbit.observations, eigenvalues, carrier_coefficients, step)
            true_modes = np.array([orbit.mode(mode_index, step) for mode_index in range(MODE_COUNT)])
            mode_errors.extend(abs(extracted - true_modes))
            target_errors.append(abs(np.sum(extracted) - orbit.target(step)))

    mode_rmse = math.sqrt(float(np.mean(np.square(mode_errors))))
    target_rmse = math.sqrt(float(np.mean(np.square(target_errors))))
    return MethodResult(
        name=name,
        eigenvalues=eigenvalues,
        carrier=carrier_coefficients,
        mode_rmse=mode_rmse,
        target_rmse=target_rmse,
        target_max=float(max(target_errors)),
    )


def projector_gain(eigenvalues: np.ndarray) -> float:
    full_eigenvalues = np.concatenate(([1.0], eigenvalues))
    gains = []
    for mode_index, eigenvalue in enumerate(eigenvalues):
        weights = projector_weights(full_eigenvalues, mode_index + 1)
        gains.append(float(np.sum(np.abs(weights))))
    return max(gains)


def min_gap(eigenvalues: np.ndarray) -> float:
    return min(
        abs(eigenvalues[i] - eigenvalues[j])
        for i in range(len(eigenvalues))
        for j in range(i + 1, len(eigenvalues))
    )


def run_regime(regime: Regime, seed: int) -> tuple[list[MethodResult], np.ndarray]:
    rng = random.Random(seed)
    train = generate_orbits(regime, regime.train_orbits, rng)
    test = generate_orbits(regime, regime.test_orbits, rng)
    true_eigenvalues = np.array(regime.eigenvalues, dtype=float)

    raw_eigenvalues = match_eigenvalues(
        true_eigenvalues,
        estimate_eigenvalues_prony(train, MODE_COUNT, diff_order=1),
    )
    prony_eigenvalues = match_eigenvalues(
        true_eigenvalues,
        estimate_eigenvalues_prony(train, MODE_COUNT, diff_order=regime.model_degree + 1),
    )
    learned_raw, learned_carrier = fit_spectral_layer(train, regime, prony_eigenvalues)
    learned_eigenvalues = match_eigenvalues(true_eigenvalues, learned_raw)

    true_model_carrier = np.array(regime.carrier[: regime.model_degree], dtype=float)
    true_carrier = np.array(regime.carrier, dtype=float)

    results = [
        evaluate("raw prony", test, raw_eigenvalues, np.zeros(regime.model_degree)),
        evaluate("learned layer", test, learned_eigenvalues, learned_carrier),
        evaluate("true eigs", test, true_eigenvalues, fit_carrier(train, true_eigenvalues, regime.model_degree)),
        evaluate("oracle", test, true_eigenvalues, true_carrier),
    ]

    if len(true_model_carrier) != len(true_carrier):
        results.insert(
            -1,
            evaluate("oracle clipped", test, true_eigenvalues, true_model_carrier),
        )

    return results, learned_eigenvalues


def fmt(values: np.ndarray, digits: int = 4) -> str:
    return "[" + ", ".join(f"{float(np.real(value)):.{digits}f}" for value in values) + "]"


def main() -> None:
    regimes = [
        Regime(
            name="separated quadratic carrier",
            eigenvalues=(1.28, 0.74, 0.46, -0.62),
            bounds=((1.05, 1.42), (0.55, 0.92), (0.25, 0.62), (-0.82, -0.35)),
            carrier=(0.42, -0.014),
            model_degree=2,
            noise=0.01,
        ),
        Regime(
            name="close eigenvalue gap",
            eigenvalues=(1.18, 1.145, 0.74, -0.62),
            bounds=((1.08, 1.28), (1.05, 1.24), (0.55, 0.92), (-0.82, -0.35)),
            carrier=(0.42, -0.014),
            model_degree=2,
            noise=0.006,
        ),
        Regime(
            name="cubic carrier mis-modeled as quadratic",
            eigenvalues=(1.28, 0.74, 0.46, -0.62),
            bounds=((1.05, 1.42), (0.55, 0.92), (0.25, 0.62), (-0.82, -0.35)),
            carrier=(0.42, -0.014, 0.0011),
            model_degree=2,
            noise=0.01,
        ),
        Regime(
            name="cubic carrier with matched model",
            eigenvalues=(1.28, 0.74, 0.46, -0.62),
            bounds=((1.05, 1.42), (0.55, 0.92), (0.25, 0.62), (-0.82, -0.35)),
            carrier=(0.42, -0.014, 0.0011),
            model_degree=3,
            noise=0.01,
        ),
    ]

    print("N-mode cocycle-corrected world-model demo")
    print("model: y[j,t] = sum_m A[j,m] lambda[m]^t + B[j] + shared carrier(t) + noise")
    print("projector: Lagrange finite-shift filter after carrier subtraction; offset is eigenvalue 1")
    print()

    for index, regime in enumerate(regimes):
        true_eigenvalues = np.array(regime.eigenvalues, dtype=float)
        results, learned_eigenvalues = run_regime(regime, BASE_SEED + 97 * index)

        print(regime.name)
        print(f"  true eigenvalues:    {fmt(true_eigenvalues)}")
        print(f"  learned eigenvalues: {fmt(learned_eigenvalues)}")
        print(f"  min spectral gap:    {min_gap(true_eigenvalues):.6g}")
        print(f"  projector gain:      {projector_gain(true_eigenvalues):.6g}")
        print(f"  modeled carrier deg: {regime.model_degree}; true deg: {len(regime.carrier)}")
        print(f"  {'method':<15} {'mode rmse':>12} {'target rmse':>12} {'target max':>12}")
        for result in results:
            print(
                f"  {result.name:<15} "
                f"{result.mode_rmse:>12.6g} "
                f"{result.target_rmse:>12.6g} "
                f"{result.target_max:>12.6g}"
            )
        print()


if __name__ == "__main__":
    main()
