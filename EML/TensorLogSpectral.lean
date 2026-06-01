/-
  # Tensor-log spectral bridge

  The operator identity

      log (A ⊗ B) = log A ⊗ I + I ⊗ log B

  needs matrix/operator hypotheses and compatible logarithm branches.  This file
  formalizes its scalar spectral shadow over positive real eigenvalues:
  tensor/product composition multiplies eigenvalues, while logarithmic
  generators add.
-/

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

open Real
open scoped BigOperators

namespace EML.Identities

namespace TensorLogSpectral

/-- Scalar shadow of a tensor-product eigenvalue. -/
def tensorEigenvalue (lam mu : ℝ) : ℝ :=
  lam * mu

/-- Logarithmic generator coordinate of a positive eigenvalue. -/
noncomputable def logGenerator (lam : ℝ) : ℝ :=
  log lam

/-- Tensor/product spectra become additive in log-generator coordinates. -/
theorem logGenerator_tensorEigenvalue {lam mu : ℝ} (hlam : lam ≠ 0) (hmu : mu ≠ 0) :
    logGenerator (tensorEigenvalue lam mu) = logGenerator lam + logGenerator mu := by
  simpa [logGenerator, tensorEigenvalue] using Real.log_mul hlam hmu

/-- Exponentiating additive generators recovers the product/tensor eigenvalue. -/
theorem exp_add_generator_eq_tensorEigenvalue (x y : ℝ) :
    exp (x + y) = tensorEigenvalue (exp x) (exp y) := by
  simpa [tensorEigenvalue] using Real.exp_add x y

/-- If subsystem eigenvalues are parameterized by generators, the joint
    tensor/product generator is their sum. -/
theorem log_tensorEigenvalue_exp (x y : ℝ) :
    logGenerator (tensorEigenvalue (exp x) (exp y)) = x + y := by
  rw [logGenerator_tensorEigenvalue (exp_ne_zero x) (exp_ne_zero y)]
  simp [logGenerator]

/-- The same additivity over a finite tensor product of scalar eigenvalues. -/
theorem log_prod_eigenvalues {ι : Type*} (s : Finset ι) (lam : ι → ℝ)
    (h : ∀ i ∈ s, lam i ≠ 0) :
    log (∏ i ∈ s, lam i) = ∑ i ∈ s, log (lam i) := by
  exact Real.log_prod h

/-- Powers of a product/tensor eigenvalue have additive log growth rate. -/
theorem log_tensorEigenvalue_pow {lam mu : ℝ} (hlam : lam ≠ 0) (hmu : mu ≠ 0)
    (n : ℕ) :
    log ((tensorEigenvalue lam mu) ^ n) =
      (n : ℝ) * (logGenerator lam + logGenerator mu) := by
  unfold tensorEigenvalue logGenerator
  rw [Real.log_pow, Real.log_mul hlam hmu]

end TensorLogSpectral

end EML.Identities
