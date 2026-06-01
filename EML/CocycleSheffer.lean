/-
  # Cocycle-Sheffer extraction

  A cocycle carrier makes the corrected difference of an augmented function
  equal to the difference of the target.  If the target is an eigenfunction
  for the chosen transform, that corrected difference is the eigenvalue gap
  times the target, so division by the gap recovers the target.
-/
import EML.CocycleCarrier
import Mathlib.Tactic

namespace EML.Identities

namespace CocycleSheffer

variable {G X K : Type*} [Field K]

/-- The carrier-corrected transform difference of the augmented target. -/
def carrierDifference (C : CocycleCarrier G X K) (g : X → K) (γ : G) (x : X) : K :=
  C.transform γ (C.augment g) x - C.augment g x - C.cocycle γ x

/-- The spectral extraction operator, normalized by the eigenvalue gap. -/
def spectralExtract (C : CocycleCarrier G X K) (g : X → K) (γ : G) (x : X)
    (lam : K) : K :=
  carrierDifference C g γ x / (lam - 1)

/-- A target is an eigenfunction for one carrier transform. -/
def IsEigenTarget (C : CocycleCarrier G X K) (g : X → K) (γ : G) (lam : K) : Prop :=
  ∀ x, C.valid γ x → C.transform γ g x = lam * g x

/-- The carrier-corrected difference is exactly the target difference. -/
theorem carrierDifference_eq_targetDifference
    (C : CocycleCarrier G X K) (g : X → K) (γ : G) (x : X)
    (hvalid : C.valid γ x) :
    carrierDifference C g γ x = C.transform γ g x - g x := by
  simpa [carrierDifference] using CocycleCarrier.cancellation C g γ x hvalid

/-- If the target is a pointwise eigenfunction, the corrected difference is
    the eigenvalue gap times the target. -/
theorem carrierDifference_eq_eigenGap_mul
    (C : CocycleCarrier G X K) (g : X → K) (γ : G) (x : X) (lam : K)
    (hvalid : C.valid γ x) (heigen : C.transform γ g x = lam * g x) :
    carrierDifference C g γ x = (lam - 1) * g x := by
  calc
    carrierDifference C g γ x = C.transform γ g x - g x :=
      carrierDifference_eq_targetDifference C g γ x hvalid
    _ = lam * g x - g x := by rw [heigen]
    _ = (lam - 1) * g x := by ring

/-- Spectral extraction: for a nontrivial eigenvalue, the normalized
    carrier-corrected difference recovers the target value. -/
theorem spectralExtract_eq_target
    (C : CocycleCarrier G X K) (g : X → K) (γ : G) (x : X) (lam : K)
    (hvalid : C.valid γ x) (heigen : C.transform γ g x = lam * g x)
    (hgap : lam - 1 ≠ 0) :
    spectralExtract C g γ x lam = g x := by
  unfold spectralExtract
  rw [carrierDifference_eq_eigenGap_mul C g γ x lam hvalid heigen]
  field_simp [hgap]

/-- Pointwise extraction from a transform-level eigenfunction hypothesis. -/
theorem spectralExtract_eq_target_of_eigen
    (C : CocycleCarrier G X K) (g : X → K) (γ : G) (lam : K)
    (heigen : IsEigenTarget C g γ lam) (hgap : lam - 1 ≠ 0)
    (x : X) (hvalid : C.valid γ x) :
    spectralExtract C g γ x lam = g x :=
  spectralExtract_eq_target C g γ x lam hvalid (heigen x hvalid) hgap

end CocycleSheffer

end EML.Identities
