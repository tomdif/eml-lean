#!/usr/bin/env python3
"""Empirical demo for cocycle-corrected spectral extraction.

The experiment uses observations of the form

    F(x) = target(x) + carrier(x)

where the target is an eigenfunction for a transform T, and the carrier
contributes a known additive cocycle:

    target(T x) = lambda * target(x)
    carrier(T x) - carrier(x) = delta

Then the corrected finite difference

    (F(T x) - F(x) - delta) / (lambda - 1)

recovers the target. The raw finite difference leaves the carrier bias in
place, which is exactly the failure mode this formalization isolates.
"""

from __future__ import annotations

import cmath
import math
import random
from dataclasses import dataclass
from typing import Callable


Number = complex


@dataclass(frozen=True)
class ExtractionCase:
    name: str
    points: list[float]
    target: Callable[[float], Number]
    carrier: Callable[[float], Number]
    transform: Callable[[float], float]
    eigenvalue: Number
    cocycle: Number
    complex_noise: bool = False


@dataclass(frozen=True)
class Result:
    case_name: str
    noise_std: float
    raw_rmse: float
    corrected_rmse: float
    raw_max_error: float
    corrected_max_error: float

    @property
    def improvement(self) -> float:
        if self.corrected_rmse == 0:
            return math.inf
        return self.raw_rmse / self.corrected_rmse


def add_noise(value: Number, std: float, rng: random.Random, complex_noise: bool) -> Number:
    if std == 0:
        return value
    if complex_noise:
        return value + complex(rng.gauss(0.0, std), rng.gauss(0.0, std))
    return value + rng.gauss(0.0, std)


def summarize_errors(predicted: list[Number], expected: list[Number]) -> tuple[float, float]:
    if len(predicted) != len(expected):
        raise ValueError("predicted and expected lists must have the same length")
    errors = [abs(a - b) for a, b in zip(predicted, expected)]
    rmse = math.sqrt(sum(error * error for error in errors) / len(errors))
    return rmse, max(errors)


def evaluate(case: ExtractionCase, noise_std: float, rng: random.Random) -> Result:
    raw: list[Number] = []
    corrected: list[Number] = []
    expected: list[Number] = []

    denominator = case.eigenvalue - 1
    if abs(denominator) < 1e-12:
        raise ValueError(f"{case.name}: eigenvalue is too close to 1")

    for x in case.points:
        tx = case.transform(x)

        fx = add_noise(case.target(x) + case.carrier(x), noise_std, rng, case.complex_noise)
        ftx = add_noise(case.target(tx) + case.carrier(tx), noise_std, rng, case.complex_noise)

        raw.append((ftx - fx) / denominator)
        corrected.append((ftx - fx - case.cocycle) / denominator)
        expected.append(case.target(x))

    raw_rmse, raw_max_error = summarize_errors(raw, expected)
    corrected_rmse, corrected_max_error = summarize_errors(corrected, expected)

    return Result(
        case_name=case.name,
        noise_std=noise_std,
        raw_rmse=raw_rmse,
        corrected_rmse=corrected_rmse,
        raw_max_error=raw_max_error,
        corrected_max_error=corrected_max_error,
    )


def translation_case() -> ExtractionCase:
    beta = 0.7
    alpha = 1.3
    shift = 0.4
    points = [-1.5 + i * 0.05 for i in range(61)]

    return ExtractionCase(
        name="translation / exp target",
        points=points,
        target=lambda t: math.exp(beta * t),
        carrier=lambda t: alpha * t,
        transform=lambda t: t + shift,
        eigenvalue=math.exp(beta * shift),
        cocycle=alpha * shift,
    )


def dilation_case() -> ExtractionCase:
    power = 1.7
    alpha = -0.8
    scale = 1.6
    points = [0.35 + i * 0.045 for i in range(61)]

    return ExtractionCase(
        name="dilation / power target",
        points=points,
        target=lambda x: x**power,
        carrier=lambda x: alpha * math.log(x),
        transform=lambda x: scale * x,
        eigenvalue=scale**power,
        cocycle=alpha * math.log(scale),
    )


def phase_case() -> ExtractionCase:
    frequency = 3
    alpha = 0.6
    shift = 0.45
    points = [-math.pi + i * (2 * math.pi / 96) for i in range(97)]

    return ExtractionCase(
        name="phase / Fourier target",
        points=points,
        target=lambda theta: cmath.exp(1j * frequency * theta),
        carrier=lambda theta: alpha * theta,
        transform=lambda theta: theta + shift,
        eigenvalue=cmath.exp(1j * frequency * shift),
        cocycle=alpha * shift,
        complex_noise=True,
    )


def print_table(results: list[Result]) -> None:
    header = (
        f"{'case':<29} {'noise':>7} {'raw rmse':>12} "
        f"{'corrected':>12} {'gain':>11} {'raw max':>12} {'corr max':>12}"
    )
    print(header)
    print("-" * len(header))
    for result in results:
        gain = "inf" if math.isinf(result.improvement) else f"{result.improvement:>10.1f}x"
        print(
            f"{result.case_name:<29} "
            f"{result.noise_std:>7.3f} "
            f"{result.raw_rmse:>12.6g} "
            f"{result.corrected_rmse:>12.6g} "
            f"{gain:>11} "
            f"{result.raw_max_error:>12.6g} "
            f"{result.corrected_max_error:>12.6g}"
        )


def main() -> None:
    rng = random.Random(20260601)
    cases = [translation_case(), dilation_case(), phase_case()]
    results: list[Result] = []

    for noise_std in [0.0, 0.01]:
        for case in cases:
            results.append(evaluate(case, noise_std, rng))

    print("Cocycle-corrected spectral extraction demo")
    print("Observation model: F = target + carrier")
    print("Extractor: (F(Tx) - F(x) - cocycle) / (eigenvalue - 1)")
    print()
    print_table(results)
    print()
    print("Interpretation: the correction removes carrier bias exactly in the noiseless")
    print("setting and keeps the estimator centered when independent measurement noise is added.")


if __name__ == "__main__":
    main()
