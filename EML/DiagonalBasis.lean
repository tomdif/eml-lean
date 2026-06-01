/-
  # Diagonal/anti-diagonal basis for EML

  The two one-variable EML traces

      F(x) = eml(x, x⁻¹) = exp(x) + log(x)
      G(x) = eml(x, x)   = exp(x) - log(x)

  form a two-channel linear basis for the `exp` and `log` components.  In
  matrix form this is the involutive Hadamard transform

      (exp, log) ↦ (F, G) = (exp + log, exp - log),

  with inverse `(F, G) ↦ ((F + G)/2, (F - G)/2)`.
-/
import EML.IdentitiesFamily

open Real

namespace EML.Identities

noncomputable section

/-! ## The two-channel transform -/

/-- The linear transform from `(exp x, log x)` coordinates to `(F x, G x)`. -/
def diagonalTransform (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 + p.2, p.1 - p.2)

/-- The inverse transform from `(F x, G x)` back to `(exp x, log x)`. -/
def diagonalTransformInv (p : ℝ × ℝ) : ℝ × ℝ :=
  ((p.1 + p.2) / 2, (p.1 - p.2) / 2)

/-- Applying the inverse after the diagonal transform recovers the input. -/
theorem diagonalTransformInv_diagonalTransform (p : ℝ × ℝ) :
    diagonalTransformInv (diagonalTransform p) = p := by
  ext <;> simp [diagonalTransformInv, diagonalTransform]

/-- Applying the diagonal transform after its inverse recovers the input. -/
theorem diagonalTransform_diagonalTransformInv (p : ℝ × ℝ) :
    diagonalTransform (diagonalTransformInv p) = p := by
  ext <;> simp [diagonalTransformInv, diagonalTransform] <;> ring

/-- The diagonal transform squares to multiplication by `2` on each channel. -/
theorem diagonalTransform_diagonalTransform (p : ℝ × ℝ) :
    diagonalTransform (diagonalTransform p) = (2 * p.1, 2 * p.2) := by
  ext <;> simp [diagonalTransform] <;> ring

/-! ## EML channels -/

/-- The target coordinates extracted by the diagonal basis. -/
def expLogCoordinates (x : ℝ) : ℝ × ℝ :=
  (Real.exp x, Real.log x)

/-- The named `F/G` channel pair. -/
def diagonalChannels (x : ℝ) : ℝ × ℝ :=
  (F x, G x)

/-- The same channels written directly as EML traces. -/
def rawEMLChannels (x : ℝ) : ℝ × ℝ :=
  (eml x x⁻¹, eml x x)

/-- The anti-diagonal EML trace is the `F` channel. -/
theorem eml_antiDiagonal_eq_F (x : ℝ) : eml x x⁻¹ = F x :=
  (F_eq_eml_inv x).symm

/-- The diagonal EML trace is the `G` channel. -/
theorem eml_diagonal_eq_G (x : ℝ) : eml x x = G x :=
  (G_eq_eml_diag x).symm

/-- The `F/G` channels are exactly the diagonal transform of `(exp, log)`. -/
theorem diagonalChannels_eq_diagonalTransform (x : ℝ) :
    diagonalChannels x = diagonalTransform (expLogCoordinates x) := by
  ext <;> simp [diagonalChannels, diagonalTransform, expLogCoordinates, F, G]

/-- The diagonal transform of `(exp, log)` gives the `F/G` channels. -/
theorem diagonalTransform_expLogCoordinates_eq_diagonalChannels (x : ℝ) :
    diagonalTransform (expLogCoordinates x) = diagonalChannels x :=
  (diagonalChannels_eq_diagonalTransform x).symm

/-- The raw EML traces agree with the named `F/G` channels. -/
theorem rawEMLChannels_eq_diagonalChannels (x : ℝ) :
    rawEMLChannels x = diagonalChannels x := by
  ext <;> simp [rawEMLChannels, diagonalChannels, F_eq_eml_inv, G_eq_eml_diag]

/-- Direct EML traces also realize the diagonal transform of `(exp, log)`. -/
theorem rawEMLChannels_eq_diagonalTransform (x : ℝ) :
    rawEMLChannels x = diagonalTransform (expLogCoordinates x) := by
  rw [rawEMLChannels_eq_diagonalChannels x, diagonalChannels_eq_diagonalTransform x]

/-- Inverting the `F/G` channels reconstructs `(exp, log)`. -/
theorem diagonalTransformInv_diagonalChannels (x : ℝ) :
    diagonalTransformInv (diagonalChannels x) = expLogCoordinates x := by
  rw [diagonalChannels_eq_diagonalTransform x, diagonalTransformInv_diagonalTransform]

/-- Inverting the raw EML traces reconstructs `(exp, log)`. -/
theorem diagonalTransformInv_rawEMLChannels (x : ℝ) :
    diagonalTransformInv (rawEMLChannels x) = expLogCoordinates x := by
  rw [rawEMLChannels_eq_diagonalChannels x, diagonalTransformInv_diagonalChannels x]

/-! ## Scalar reconstruction formulas -/

/-- `F + G = 2 * exp`, restated as a diagonal-basis channel identity. -/
theorem F_add_G_eq_two_exp (x : ℝ) : F x + G x = 2 * Real.exp x :=
  F_add_G x

/-- `F - G = 2 * log`, restated as a diagonal-basis channel identity. -/
theorem F_sub_G_eq_two_log (x : ℝ) : F x - G x = 2 * Real.log x :=
  F_sub_G x

/-- Recover `exp` as the average of the `F` and `G` channels. -/
theorem half_F_add_G_eq_exp (x : ℝ) : (F x + G x) / 2 = Real.exp x := by
  rw [F_add_G]
  ring

/-- Recover `exp` as the average of the `F` and `G` channels. -/
theorem exp_eq_half_F_add_G (x : ℝ) : Real.exp x = (F x + G x) / 2 :=
  (half_F_add_G_eq_exp x).symm

/-- Recover `log` as the half-difference of the `F` and `G` channels. -/
theorem half_F_sub_G_eq_log (x : ℝ) : (F x - G x) / 2 = Real.log x := by
  rw [F_sub_G]
  ring

/-- Recover `log` as the half-difference of the `F` and `G` channels. -/
theorem log_eq_half_F_sub_G (x : ℝ) : Real.log x = (F x - G x) / 2 :=
  (half_F_sub_G_eq_log x).symm

/-- Direct EML traces add to twice the exponential. -/
theorem eml_antiDiagonal_add_diagonal_eq_two_exp (x : ℝ) :
    eml x x⁻¹ + eml x x = 2 * Real.exp x := by
  simpa [F_eq_eml_inv, G_eq_eml_diag] using F_add_G x

/-- Direct EML traces differ by twice the logarithm. -/
theorem eml_antiDiagonal_sub_diagonal_eq_two_log (x : ℝ) :
    eml x x⁻¹ - eml x x = 2 * Real.log x := by
  simpa [F_eq_eml_inv, G_eq_eml_diag] using F_sub_G x

/-- Recover `exp` from the direct EML diagonal and anti-diagonal traces. -/
theorem half_eml_antiDiagonal_add_diagonal_eq_exp (x : ℝ) :
    (eml x x⁻¹ + eml x x) / 2 = Real.exp x := by
  rw [eml_antiDiagonal_add_diagonal_eq_two_exp]
  ring

/-- Recover `exp` from the direct EML diagonal and anti-diagonal traces. -/
theorem exp_eq_half_eml_antiDiagonal_add_diagonal (x : ℝ) :
    Real.exp x = (eml x x⁻¹ + eml x x) / 2 :=
  (half_eml_antiDiagonal_add_diagonal_eq_exp x).symm

/-- Recover `log` from the direct EML anti-diagonal minus diagonal traces. -/
theorem half_eml_antiDiagonal_sub_diagonal_eq_log (x : ℝ) :
    (eml x x⁻¹ - eml x x) / 2 = Real.log x := by
  rw [eml_antiDiagonal_sub_diagonal_eq_two_log]
  ring

/-- Recover `log` from the direct EML anti-diagonal minus diagonal traces. -/
theorem log_eq_half_eml_antiDiagonal_sub_diagonal (x : ℝ) :
    Real.log x = (eml x x⁻¹ - eml x x) / 2 :=
  (half_eml_antiDiagonal_sub_diagonal_eq_log x).symm

end

end EML.Identities
