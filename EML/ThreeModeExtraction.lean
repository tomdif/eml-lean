/-
  # Three-mode cocycle-corrected spectral extraction

  This is the 3x3 analogue of `TwoModeExtraction`.

  If

      F n = a * λ^n + b * μ^n + d * ν^n + c n,

  then carrier cancellation gives

      D n = F(n+1) - F n - (c(n+1) - c n)
          = a * λ^n * (λ - 1)
          + b * μ^n * (μ - 1)
          + d * ν^n * (ν - 1).

  Three consecutive corrected differences form a 3x3 spectral system.  Applying
  the quadratic annihilator of the other two eigenvalues isolates each mode.
-/

import Mathlib.Tactic

namespace EML.Identities

namespace ThreeModeExtraction

variable {K : Type*} [Field K]

/-- A three-mode spectral target. -/
def threeModeTarget (a b d lam mu nu : K) (n : ℕ) : K :=
  a * lam ^ n + b * mu ^ n + d * nu ^ n

/-- Carrier-corrected adjacent difference for a sequence. -/
def correctedDiff (F c : ℕ → K) (n : ℕ) : K :=
  F (n + 1) - F n - (c (n + 1) - c n)

/-- Projection of the `lam`-mode from three consecutive corrected differences. -/
def modeLamProject (D : ℕ → K) (lam mu nu : K) (n : ℕ) : K :=
  (D (n + 2) - (mu + nu) * D (n + 1) + mu * nu * D n) /
    ((lam - 1) * (lam - mu) * (lam - nu))

/-- Projection of the `mu`-mode from three consecutive corrected differences. -/
def modeMuProject (D : ℕ → K) (lam mu nu : K) (n : ℕ) : K :=
  (D (n + 2) - (lam + nu) * D (n + 1) + lam * nu * D n) /
    ((mu - 1) * (mu - lam) * (mu - nu))

/-- Projection of the `nu`-mode from three consecutive corrected differences. -/
def modeNuProject (D : ℕ → K) (lam mu nu : K) (n : ℕ) : K :=
  (D (n + 2) - (lam + mu) * D (n + 1) + lam * mu * D n) /
    ((nu - 1) * (nu - lam) * (nu - mu))

/-- Carrier cancellation leaves the three spectral difference terms. -/
theorem correctedDiff_threeMode
    {F c : ℕ → K} {a b d lam mu nu : K}
    (hF : ∀ n, F n = threeModeTarget a b d lam mu nu n + c n) (n : ℕ) :
    correctedDiff F c n =
      a * lam ^ n * (lam - 1)
        + b * mu ^ n * (mu - 1)
        + d * nu ^ n * (nu - 1) := by
  rw [correctedDiff, hF (n + 1), hF n, threeModeTarget, threeModeTarget]
  rw [pow_succ, pow_succ, pow_succ]
  ring

/-- The `lam`-mode projection from an abstract corrected-difference sequence. -/
theorem modeLamProject_eq
    {D : ℕ → K} {a b d lam mu nu : K}
    (hD : ∀ n,
      D n = a * lam ^ n * (lam - 1)
        + b * mu ^ n * (mu - 1)
        + d * nu ^ n * (nu - 1))
    (hlam : lam - 1 ≠ 0) (hlam_mu : lam - mu ≠ 0)
    (hlam_nu : lam - nu ≠ 0) (n : ℕ) :
    modeLamProject D lam mu nu n = a * lam ^ n := by
  have hden : (lam - 1) * (lam - mu) * (lam - nu) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hlam hlam_mu) hlam_nu
  have hnum :
      D (n + 2) - (mu + nu) * D (n + 1) + mu * nu * D n =
        ((lam - 1) * (lam - mu) * (lam - nu)) * (a * lam ^ n) := by
    rw [hD (n + 2), hD (n + 1), hD n]
    rw [show n + 2 = (n + 1) + 1 by omega]
    repeat rw [pow_succ]
    ring
  unfold modeLamProject
  rw [hnum]
  field_simp [hden]

/-- The `mu`-mode projection from an abstract corrected-difference sequence. -/
theorem modeMuProject_eq
    {D : ℕ → K} {a b d lam mu nu : K}
    (hD : ∀ n,
      D n = a * lam ^ n * (lam - 1)
        + b * mu ^ n * (mu - 1)
        + d * nu ^ n * (nu - 1))
    (hmu : mu - 1 ≠ 0) (hmu_lam : mu - lam ≠ 0)
    (hmu_nu : mu - nu ≠ 0) (n : ℕ) :
    modeMuProject D lam mu nu n = b * mu ^ n := by
  have hden : (mu - 1) * (mu - lam) * (mu - nu) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hmu hmu_lam) hmu_nu
  have hnum :
      D (n + 2) - (lam + nu) * D (n + 1) + lam * nu * D n =
        ((mu - 1) * (mu - lam) * (mu - nu)) * (b * mu ^ n) := by
    rw [hD (n + 2), hD (n + 1), hD n]
    rw [show n + 2 = (n + 1) + 1 by omega]
    repeat rw [pow_succ]
    ring
  unfold modeMuProject
  rw [hnum]
  field_simp [hden]

/-- The `nu`-mode projection from an abstract corrected-difference sequence. -/
theorem modeNuProject_eq
    {D : ℕ → K} {a b d lam mu nu : K}
    (hD : ∀ n,
      D n = a * lam ^ n * (lam - 1)
        + b * mu ^ n * (mu - 1)
        + d * nu ^ n * (nu - 1))
    (hnu : nu - 1 ≠ 0) (hnu_lam : nu - lam ≠ 0)
    (hnu_mu : nu - mu ≠ 0) (n : ℕ) :
    modeNuProject D lam mu nu n = d * nu ^ n := by
  have hden : (nu - 1) * (nu - lam) * (nu - mu) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hnu hnu_lam) hnu_mu
  have hnum :
      D (n + 2) - (lam + mu) * D (n + 1) + lam * mu * D n =
        ((nu - 1) * (nu - lam) * (nu - mu)) * (d * nu ^ n) := by
    rw [hD (n + 2), hD (n + 1), hD n]
    rw [show n + 2 = (n + 1) + 1 by omega]
    repeat rw [pow_succ]
    ring
  unfold modeNuProject
  rw [hnum]
  field_simp [hden]

/-- Direct extraction of the `lam`-mode from a carrier-augmented observation. -/
theorem modeLamProject_correctedDiff_eq
    {F c : ℕ → K} {a b d lam mu nu : K}
    (hF : ∀ n, F n = threeModeTarget a b d lam mu nu n + c n)
    (hlam : lam - 1 ≠ 0) (hlam_mu : lam - mu ≠ 0)
    (hlam_nu : lam - nu ≠ 0) (n : ℕ) :
    modeLamProject (correctedDiff F c) lam mu nu n = a * lam ^ n := by
  apply modeLamProject_eq (a := a) (b := b) (d := d) (lam := lam) (mu := mu) (nu := nu)
  · intro k
    exact correctedDiff_threeMode hF k
  · exact hlam
  · exact hlam_mu
  · exact hlam_nu

/-- Direct extraction of the `mu`-mode from a carrier-augmented observation. -/
theorem modeMuProject_correctedDiff_eq
    {F c : ℕ → K} {a b d lam mu nu : K}
    (hF : ∀ n, F n = threeModeTarget a b d lam mu nu n + c n)
    (hmu : mu - 1 ≠ 0) (hmu_lam : mu - lam ≠ 0)
    (hmu_nu : mu - nu ≠ 0) (n : ℕ) :
    modeMuProject (correctedDiff F c) lam mu nu n = b * mu ^ n := by
  apply modeMuProject_eq (a := a) (b := b) (d := d) (lam := lam) (mu := mu) (nu := nu)
  · intro k
    exact correctedDiff_threeMode hF k
  · exact hmu
  · exact hmu_lam
  · exact hmu_nu

/-- Direct extraction of the `nu`-mode from a carrier-augmented observation. -/
theorem modeNuProject_correctedDiff_eq
    {F c : ℕ → K} {a b d lam mu nu : K}
    (hF : ∀ n, F n = threeModeTarget a b d lam mu nu n + c n)
    (hnu : nu - 1 ≠ 0) (hnu_lam : nu - lam ≠ 0)
    (hnu_mu : nu - mu ≠ 0) (n : ℕ) :
    modeNuProject (correctedDiff F c) lam mu nu n = d * nu ^ n := by
  apply modeNuProject_eq (a := a) (b := b) (d := d) (lam := lam) (mu := mu) (nu := nu)
  · intro k
    exact correctedDiff_threeMode hF k
  · exact hnu
  · exact hnu_lam
  · exact hnu_mu

/-- Corrected three-mode differences obey a third-order annihilating recurrence. -/
theorem correctedDiff_threeMode_annihilating
    {D : ℕ → K} {a b d lam mu nu : K}
    (hD : ∀ n,
      D n = a * lam ^ n * (lam - 1)
        + b * mu ^ n * (mu - 1)
        + d * nu ^ n * (nu - 1))
    (n : ℕ) :
    D (n + 3)
      - (lam + mu + nu) * D (n + 2)
      + (lam * mu + lam * nu + mu * nu) * D (n + 1)
      - lam * mu * nu * D n = 0 := by
  rw [hD (n + 3), hD (n + 2), hD (n + 1), hD n]
  rw [show n + 3 = (n + 2) + 1 by omega]
  rw [show n + 2 = (n + 1) + 1 by omega]
  repeat rw [pow_succ]
  ring

/-- The annihilating recurrence directly for a carrier-augmented observation. -/
theorem correctedDiff_observation_annihilating
    {F c : ℕ → K} {a b d lam mu nu : K}
    (hF : ∀ n, F n = threeModeTarget a b d lam mu nu n + c n)
    (n : ℕ) :
    correctedDiff F c (n + 3)
      - (lam + mu + nu) * correctedDiff F c (n + 2)
      + (lam * mu + lam * nu + mu * nu) * correctedDiff F c (n + 1)
      - lam * mu * nu * correctedDiff F c n = 0 := by
  exact correctedDiff_threeMode_annihilating
    (D := correctedDiff F c) (a := a) (b := b) (d := d)
    (lam := lam) (mu := mu) (nu := nu)
    (fun k => correctedDiff_threeMode hF k) n

end ThreeModeExtraction

end EML.Identities
