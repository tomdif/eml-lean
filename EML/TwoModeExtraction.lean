/-
  # Two-mode cocycle-corrected spectral extraction

  The one-mode theorem in `CocycleSheffer` says that a single corrected
  difference extracts one eigencomponent.  This file formalizes the next
  algebraic step: two consecutive corrected differences extract two hidden
  eigenmodes.

  If

      F n = a * λ^n + b * μ^n + c n,

  then subtracting the carrier cocycle `c (n+1) - c n` gives

      D n = F(n+1) - F n - (c(n+1) - c n)
          = a * λ^n * (λ - 1) + b * μ^n * (μ - 1).

  The pair `(D n, D(n+1))` is a 2x2 spectral system.  When
  `λ ≠ 1`, `μ ≠ 1`, and `λ ≠ μ`, explicit projection formulas recover
  the two modes `a * λ^n` and `b * μ^n`.
-/

import Mathlib.Tactic

namespace EML.Identities

namespace TwoModeExtraction

variable {K : Type*} [Field K]

/-- A two-mode spectral target. -/
def twoModeTarget (a b lam mu : K) (n : ℕ) : K :=
  a * lam ^ n + b * mu ^ n

/-- Carrier-corrected adjacent difference for a sequence. -/
def correctedDiff (F c : ℕ → K) (n : ℕ) : K :=
  F (n + 1) - F n - (c (n + 1) - c n)

/-- Projection of the first mode from two consecutive corrected differences. -/
def mode1Project (D : ℕ → K) (lam mu : K) (n : ℕ) : K :=
  (D (n + 1) - mu * D n) / ((lam - 1) * (lam - mu))

/-- Projection of the second mode from two consecutive corrected differences. -/
def mode2Project (D : ℕ → K) (lam mu : K) (n : ℕ) : K :=
  (lam * D n - D (n + 1)) / ((mu - 1) * (lam - mu))

/-- The determinant of the two-difference spectral system.

    Its nonzero factors are exactly the identifiability conditions:
    nontrivial eigenvalues and separated modes. -/
theorem twoMode_determinant_eq
    (lam mu : K) :
    (lam - 1) * (mu * (mu - 1)) - (lam * (lam - 1)) * (mu - 1) =
      - ((lam - 1) * (mu - 1) * (lam - mu)) := by
  ring

/-- If an observation is a two-mode target plus a carrier, subtracting the
    carrier cocycle leaves only the spectral difference. -/
theorem correctedDiff_twoMode
    {F c : ℕ → K} {a b lam mu : K}
    (hF : ∀ n, F n = twoModeTarget a b lam mu n + c n) (n : ℕ) :
    correctedDiff F c n =
      a * lam ^ n * (lam - 1) + b * mu ^ n * (mu - 1) := by
  rw [correctedDiff, hF (n + 1), hF n, twoModeTarget, twoModeTarget]
  rw [pow_succ, pow_succ]
  ring

/-- First-mode projection from an abstract corrected-difference sequence. -/
theorem mode1Project_eq
    {D : ℕ → K} {a b lam mu : K}
    (hD : ∀ n, D n = a * lam ^ n * (lam - 1) + b * mu ^ n * (mu - 1))
    (hlam : lam - 1 ≠ 0) (hsep : lam - mu ≠ 0) (n : ℕ) :
    mode1Project D lam mu n = a * lam ^ n := by
  have hden : (lam - 1) * (lam - mu) ≠ 0 := mul_ne_zero hlam hsep
  have hnum :
      D (n + 1) - mu * D n =
        ((lam - 1) * (lam - mu)) * (a * lam ^ n) := by
    rw [hD (n + 1), hD n, pow_succ, pow_succ]
    ring
  unfold mode1Project
  rw [hnum]
  field_simp [hden]

/-- Second-mode projection from an abstract corrected-difference sequence. -/
theorem mode2Project_eq
    {D : ℕ → K} {a b lam mu : K}
    (hD : ∀ n, D n = a * lam ^ n * (lam - 1) + b * mu ^ n * (mu - 1))
    (hmu : mu - 1 ≠ 0) (hsep : lam - mu ≠ 0) (n : ℕ) :
    mode2Project D lam mu n = b * mu ^ n := by
  have hden : (mu - 1) * (lam - mu) ≠ 0 := mul_ne_zero hmu hsep
  have hnum :
      lam * D n - D (n + 1) =
        ((mu - 1) * (lam - mu)) * (b * mu ^ n) := by
    rw [hD (n + 1), hD n, pow_succ, pow_succ]
    ring
  unfold mode2Project
  rw [hnum]
  field_simp [hden]

/-- First-mode extraction directly from a carrier-augmented observation. -/
theorem mode1Project_correctedDiff_eq
    {F c : ℕ → K} {a b lam mu : K}
    (hF : ∀ n, F n = twoModeTarget a b lam mu n + c n)
    (hlam : lam - 1 ≠ 0) (hsep : lam - mu ≠ 0) (n : ℕ) :
    mode1Project (correctedDiff F c) lam mu n = a * lam ^ n := by
  apply mode1Project_eq (a := a) (b := b) (lam := lam) (mu := mu)
  · intro k
    exact correctedDiff_twoMode hF k
  · exact hlam
  · exact hsep

/-- Second-mode extraction directly from a carrier-augmented observation. -/
theorem mode2Project_correctedDiff_eq
    {F c : ℕ → K} {a b lam mu : K}
    (hF : ∀ n, F n = twoModeTarget a b lam mu n + c n)
    (hmu : mu - 1 ≠ 0) (hsep : lam - mu ≠ 0) (n : ℕ) :
    mode2Project (correctedDiff F c) lam mu n = b * mu ^ n := by
  apply mode2Project_eq (a := a) (b := b) (lam := lam) (mu := mu)
  · intro k
    exact correctedDiff_twoMode hF k
  · exact hmu
  · exact hsep

/-- Corrected two-mode differences obey a second-order annihilating recurrence.

    This is the Prony/annihilating-filter form of the same extraction law:
    after carrier cancellation, the remaining signal has characteristic roots
    `lam` and `mu`. -/
theorem correctedDiff_twoMode_annihilating
    {D : ℕ → K} {a b lam mu : K}
    (hD : ∀ n, D n = a * lam ^ n * (lam - 1) + b * mu ^ n * (mu - 1))
    (n : ℕ) :
    D (n + 2) - (lam + mu) * D (n + 1) + lam * mu * D n = 0 := by
  rw [hD (n + 2), hD (n + 1), hD n]
  rw [show n + 2 = (n + 1) + 1 by omega, pow_succ]
  rw [pow_succ, pow_succ]
  ring

/-- The annihilating recurrence directly for a carrier-augmented observation. -/
theorem correctedDiff_observation_annihilating
    {F c : ℕ → K} {a b lam mu : K}
    (hF : ∀ n, F n = twoModeTarget a b lam mu n + c n)
    (n : ℕ) :
    correctedDiff F c (n + 2)
      - (lam + mu) * correctedDiff F c (n + 1)
      + lam * mu * correctedDiff F c n = 0 := by
  exact correctedDiff_twoMode_annihilating
    (D := correctedDiff F c) (a := a) (b := b) (lam := lam) (mu := mu)
    (fun k => correctedDiff_twoMode hF k) n

end TwoModeExtraction

end EML.Identities
