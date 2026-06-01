/-
  # Modular bridge consequences from `CocycleCarrier`

  This file is intentionally small: it packages the modular, eta, and
  Eichler carrier instances from `CocycleCarrier.lean` into theorem statements
  that look like the earlier hand-written cocycle identities.
-/
import EML.CocycleCarrier

open Complex ModularGroup ModularForm
open UpperHalfPlane hiding I
open scoped ModularForm MatrixGroups Real

namespace EML.Identities.ModularBridge

/-- The parabolic `T^n` identity recovered from the uniform carrier interface. -/
theorem modularT_pow_from_carrier (g : ℍ → ℂ) (n : ℤ) (τ : ℍ) :
    ModularCocycle.F_mod g (ModularGroup.T ^ n • τ) - ModularCocycle.F_mod g τ - (n : ℂ)
      = g (ModularGroup.T ^ n • τ) - g τ := by
  simpa [modularTLinearCarrier, CocycleCarrier.augment, CocycleCarrier.ofPointAction,
    ModularCocycle.F_mod] using
    (CocycleCarrier.cancellation modularTLinearCarrier g n τ trivial)

/-- If the target is invariant under `T^n`, the augmented function shifts by `n`. -/
theorem modularT_pow_invariant_from_carrier
    (g : ℍ → ℂ) (n : ℤ) (h_g_inv : ∀ τ : ℍ, g (ModularGroup.T ^ n • τ) = g τ)
    (τ : ℍ) :
    ModularCocycle.F_mod g (ModularGroup.T ^ n • τ) - ModularCocycle.F_mod g τ = (n : ℂ) := by
  have h := modularT_pow_from_carrier g n τ
  rw [h_g_inv τ, sub_self] at h
  exact sub_eq_zero.mp h

/-- The logarithmic `S` identity recovered from the uniform carrier interface. -/
theorem modularS_from_carrier (g : ℍ → ℂ) (τ : ℍ) :
    SCocycle.F_mod_S g (ModularGroup.S • τ) - SCocycle.F_mod_S g τ
        - (π * Complex.I - 2 * Complex.log (τ : ℂ))
      = g (ModularGroup.S • τ) - g τ := by
  simpa [modularSLogCarrier, CocycleCarrier.augment, CocycleCarrier.ofPointAction,
    SCocycle.F_mod_S] using
    (CocycleCarrier.cancellation modularSLogCarrier g () τ trivial)

/-- If the target is `S`-invariant, the logarithmic carrier supplies the whole shift. -/
theorem modularS_invariant_from_carrier
    (g : ℍ → ℂ) (h_g_inv : ∀ τ : ℍ, g (ModularGroup.S • τ) = g τ) (τ : ℍ) :
    SCocycle.F_mod_S g (ModularGroup.S • τ) - SCocycle.F_mod_S g τ
      = π * Complex.I - 2 * Complex.log (τ : ℂ) := by
  have h := modularS_from_carrier g τ
  rw [h_g_inv τ, sub_self] at h
  exact sub_eq_zero.mp h

/-- The eta `T` additive cocycle recovered from the uniform carrier interface. -/
theorem etaT_from_carrier
    (g : ℍ → ℂ) (τ : ℍ)
    (hbranch :
      Complex.arg (Complex.exp ((π : ℂ) * Complex.I / 12))
        + Complex.arg (ModularForm.eta (τ : ℂ)) ∈ Set.Ioc (-(π : ℝ)) π) :
    EtaCocycle.F_mod_eta g (ModularGroup.T • τ) - EtaCocycle.F_mod_eta g τ
        - ((π : ℂ) * Complex.I / 12)
      = g (ModularGroup.T • τ) - g τ := by
  simpa [etaTLogCarrier, CocycleCarrier.augment, CocycleCarrier.ofPointAction,
    EtaCocycle.F_mod_eta] using
    (CocycleCarrier.cancellation etaTLogCarrier g () τ hbranch)

/-- Eta `T` specialization for invariant targets, via the carrier interface. -/
theorem etaT_invariant_from_carrier
    (g : ℍ → ℂ) (h_g_inv : ∀ τ : ℍ, g (ModularGroup.T • τ) = g τ) (τ : ℍ)
    (hbranch :
      Complex.arg (Complex.exp ((π : ℂ) * Complex.I / 12))
        + Complex.arg (ModularForm.eta (τ : ℂ)) ∈ Set.Ioc (-(π : ℝ)) π) :
    EtaCocycle.F_mod_eta g (ModularGroup.T • τ) - EtaCocycle.F_mod_eta g τ
      = (π : ℂ) * Complex.I / 12 := by
  have h := etaT_from_carrier g τ hbranch
  rw [h_g_inv τ, sub_self] at h
  exact sub_eq_zero.mp h

/-- The eta `S` additive cocycle recovered from the uniform carrier interface. -/
theorem etaS_from_carrier
    (g : ℍ → ℂ) (τ : ℍ)
    (hbranch :
      Complex.arg ((Complex.sqrt Complex.I)⁻¹ * Complex.sqrt (τ : ℂ))
        + Complex.arg (ModularForm.eta (τ : ℂ)) ∈ Set.Ioc (-(π : ℝ)) π) :
    EtaCocycle.F_mod_eta g (ModularGroup.S • τ) - EtaCocycle.F_mod_eta g τ
        - Complex.log ((Complex.sqrt Complex.I)⁻¹ * Complex.sqrt (τ : ℂ))
      = g (ModularGroup.S • τ) - g τ := by
  simpa [etaSLogCarrier, CocycleCarrier.augment, CocycleCarrier.ofPointAction,
    EtaCocycle.F_mod_eta] using
    (CocycleCarrier.cancellation etaSLogCarrier g () τ hbranch)

/-- Eta `S` specialization for invariant targets, via the carrier interface. -/
theorem etaS_invariant_from_carrier
    (g : ℍ → ℂ) (h_g_inv : ∀ τ : ℍ, g (ModularGroup.S • τ) = g τ) (τ : ℍ)
    (hbranch :
      Complex.arg ((Complex.sqrt Complex.I)⁻¹ * Complex.sqrt (τ : ℂ))
        + Complex.arg (ModularForm.eta (τ : ℂ)) ∈ Set.Ioc (-(π : ℝ)) π) :
    EtaCocycle.F_mod_eta g (ModularGroup.S • τ) - EtaCocycle.F_mod_eta g τ
      = Complex.log ((Complex.sqrt Complex.I)⁻¹ * Complex.sqrt (τ : ℂ)) := by
  have h := etaS_from_carrier g τ hbranch
  rw [h_g_inv τ, sub_self] at h
  exact sub_eq_zero.mp h

/-- Eichler slash-boundary cancellation in the same carrier language. -/
theorem eichler_from_carrier {k : ℕ}
    (data : EichlerIntegral.EichlerData k) (g : ℍ → ℂ) (γ : SL(2, ℤ)) (τ : ℍ) :
    ((CocycleCarrier.augment (eichlerCarrier data) g) ∣[(2 - (k : ℤ))] γ) τ
        - (CocycleCarrier.augment (eichlerCarrier data) g) τ
        - data.periodFunction γ τ
      = (g ∣[(2 - (k : ℤ))] γ) τ - g τ := by
  simpa [eichlerCarrier] using
    (CocycleCarrier.cancellation (eichlerCarrier data) g γ τ trivial)

/-- For a slash-invariant target, the Eichler carrier contributes exactly
the period-function cocycle. -/
theorem eichler_invariant_target_from_carrier {k : ℕ}
    (data : EichlerIntegral.EichlerData k) (g : ℍ → ℂ) (γ : SL(2, ℤ)) (τ : ℍ)
    (h_g_inv : (g ∣[(2 - (k : ℤ))] γ) τ = g τ) :
    ((CocycleCarrier.augment (eichlerCarrier data) g) ∣[(2 - (k : ℤ))] γ) τ
        - (CocycleCarrier.augment (eichlerCarrier data) g) τ
      = data.periodFunction γ τ := by
  have h := eichler_from_carrier data g γ τ
  rw [h_g_inv, sub_self] at h
  exact sub_eq_zero.mp h

end EML.Identities.ModularBridge
