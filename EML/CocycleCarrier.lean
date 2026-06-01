/-
  # A common interface for cocycle carriers

  The F-mechanism appears in several forms in this repository:

  * dilation on positive reals, with carrier `log`;
  * translation on reals, with carrier `id`;
  * modular `T` and `S` transforms on `ℍ`;
  * Dedekind-eta logarithmic multipliers;
  * Eichler period-function boundaries under slash action.

  The common structure is not merely a point action.  Eichler theory uses a
  slash action on functions, so the interface below abstracts a transform on
  functions directly.
-/
import EML.EtaCocycle
import EML.SCocycle
import EML.EichlerIntegral
import Mathlib.Tactic

open Real Complex ModularGroup
open UpperHalfPlane hiding I
open scoped Real ModularForm MatrixGroups

namespace EML.Identities

/-- A cocycle carrier for a family of transforms on functions `X → V`.

`carrier_cocycle` says that the carrier's transform differs from itself by
`cocycle γ x`, on the stated validity domain. `map_add` is the additivity
needed for universal cancellation after adjoining the carrier to a target
function `g`. -/
structure CocycleCarrier (G X V : Type*) [AddCommGroup V] where
  transform : G → (X → V) → X → V
  carrier : X → V
  cocycle : G → X → V
  valid : G → X → Prop := fun _ _ => True
  map_add :
    ∀ (γ : G) (f g : X → V) (x : X),
      transform γ (fun y => f y + g y) x = transform γ f x + transform γ g x
  carrier_cocycle :
    ∀ (γ : G) (x : X), valid γ x → transform γ carrier x - carrier x = cocycle γ x

namespace CocycleCarrier

/-- Add the carrier to a target function. -/
def augment {G X V : Type*} [AddCommGroup V] (C : CocycleCarrier G X V)
    (g : X → V) : X → V :=
  fun x => g x + C.carrier x

/-- Universal cancellation: after adding a carrier, subtracting the cocycle
    leaves only the transformed target difference. -/
theorem cancellation {G X V : Type*} [AddCommGroup V]
    (C : CocycleCarrier G X V) (g : X → V) (γ : G) (x : X)
    (hvalid : C.valid γ x) :
    C.transform γ (C.augment g) x - C.augment g x - C.cocycle γ x
      = C.transform γ g x - g x := by
  unfold augment
  rw [C.map_add γ g C.carrier x]
  have hc := C.carrier_cocycle γ x hvalid
  calc
    C.transform γ g x + C.transform γ C.carrier x - (g x + C.carrier x)
        - C.cocycle γ x
        = C.transform γ g x - g x
          + (C.transform γ C.carrier x - C.carrier x - C.cocycle γ x) := by
            abel
    _ = C.transform γ g x - g x := by
          rw [hc]
          abel

/-- Constructor for ordinary point actions. -/
def ofPointAction {G X V : Type*} [AddCommGroup V]
    (act : G → X → X) (carrier : X → V) (cocycle : G → X → V)
    (valid : G → X → Prop)
    (hcarrier : ∀ γ x, valid γ x → carrier (act γ x) - carrier x = cocycle γ x) :
    CocycleCarrier G X V where
  transform := fun γ f x => f (act γ x)
  carrier := carrier
  cocycle := cocycle
  valid := valid
  map_add := by intro γ f g x; rfl
  carrier_cocycle := hcarrier

end CocycleCarrier

/-! ## Real dilation and translation carriers -/

/-- Positive real points, used for the natural real-domain dilation carrier. -/
abbrev PosPoint := {x : ℝ // 0 < x}

/-- Dilation carrier: `log(kx) - log x = log k` on positive reals. -/
noncomputable def dilationLogCarrier : CocycleCarrier PosPoint PosPoint ℝ :=
  CocycleCarrier.ofPointAction
    (fun k x => ⟨k.1 * x.1, mul_pos k.2 x.2⟩)
    (fun x => log x.1)
    (fun k _ => log k.1)
    (fun _ _ => True)
    (by
      intro k x _
      change Real.log (k.1 * x.1) - Real.log x.1 = Real.log k.1
      rw [Real.log_mul k.2.ne' x.2.ne']
      ring)

/-- Translation carrier: `(x+a) - x = a`. -/
noncomputable def translationLinearCarrier : CocycleCarrier ℝ ℝ ℝ :=
  CocycleCarrier.ofPointAction
    (fun a x => x + a)
    (fun x => x)
    (fun a _ => a)
    (fun _ _ => True)
    (by intro a x _; ring)

/-! ## Modular carriers -/

/-- Modular `T^n` carrier with `τ ↦ τ+n`. -/
noncomputable def modularTLinearCarrier : CocycleCarrier ℤ ℍ ℂ :=
  CocycleCarrier.ofPointAction
    (fun n τ => ModularGroup.T ^ n • τ)
    (fun τ => (τ : ℂ))
    (fun n _ => (n : ℂ))
    (fun _ _ => True)
    (by
      intro n τ _
      change ((ModularGroup.T ^ n • τ : ℍ) : ℂ) - (τ : ℂ) = (n : ℂ)
      have hTn : ((ModularGroup.T ^ n • τ : ℍ) : ℂ) = (τ : ℂ) + n := by
        simpa using ModularGroup.coe_T_zpow_smul_eq (z := τ) (n := n)
      rw [hTn]
      ring)

/-- Modular `S` logarithmic carrier with principal-branch cocycle
    `π i - 2 log τ`. -/
noncomputable def modularSLogCarrier : CocycleCarrier Unit ℍ ℂ :=
  CocycleCarrier.ofPointAction
    (fun _ τ => ModularGroup.S • τ)
    (fun τ => Complex.log (τ : ℂ))
    (fun _ τ => π * Complex.I - 2 * Complex.log (τ : ℂ))
    (fun _ _ => True)
    (by
      intro _ τ _
      simpa [SCocycle.c_S] using (SCocycle.c_S_eq τ))

/-! ## Dedekind eta carriers -/

/-- Eta `T` carrier. The validity predicate is exactly the principal-log
    branch condition needed to turn the multiplicative eta law into an
    additive log cocycle. -/
noncomputable def etaTLogCarrier : CocycleCarrier Unit ℍ ℂ :=
  CocycleCarrier.ofPointAction
    (fun _ τ => ModularGroup.T • τ)
    (fun τ => Complex.log (ModularForm.eta (τ : ℂ)))
    (fun _ _ => (π : ℂ) * Complex.I / 12)
    (fun _ τ =>
      Complex.arg (Complex.exp ((π : ℂ) * Complex.I / 12))
        + Complex.arg (ModularForm.eta (τ : ℂ)) ∈ Set.Ioc (-(π : ℝ)) π)
    (by
      intro _ τ hbranch
      change Complex.log (ModularForm.eta ((ModularGroup.T • τ : ℍ) : ℂ))
          - Complex.log (ModularForm.eta (τ : ℂ)) = (π : ℂ) * Complex.I / 12
      have h := EtaCocycle.F_mod_eta_T_cocycle (fun _ : ℍ => (0 : ℂ)) τ hbranch
      have hzero :
          Complex.log (ModularForm.eta ((ModularGroup.T • τ : ℍ) : ℂ))
              - Complex.log (ModularForm.eta (τ : ℂ)) - (π : ℂ) * Complex.I / 12
            = 0 := by
        simpa [EtaCocycle.F_mod_eta] using h
      calc
        Complex.log (ModularForm.eta ((ModularGroup.T • τ : ℍ) : ℂ))
            - Complex.log (ModularForm.eta (τ : ℂ))
            = (Complex.log (ModularForm.eta ((ModularGroup.T • τ : ℍ) : ℂ))
                - Complex.log (ModularForm.eta (τ : ℂ)) - (π : ℂ) * Complex.I / 12)
                + (π : ℂ) * Complex.I / 12 := by ring
        _ = (π : ℂ) * Complex.I / 12 := by rw [hzero]; ring)

/-- Eta `S` carrier, again with the explicit principal-log branch condition. -/
noncomputable def etaSLogCarrier : CocycleCarrier Unit ℍ ℂ :=
  CocycleCarrier.ofPointAction
    (fun _ τ => ModularGroup.S • τ)
    (fun τ => Complex.log (ModularForm.eta (τ : ℂ)))
    (fun _ τ => Complex.log ((Complex.sqrt Complex.I)⁻¹ * Complex.sqrt (τ : ℂ)))
    (fun _ τ =>
      Complex.arg ((Complex.sqrt Complex.I)⁻¹ * Complex.sqrt (τ : ℂ))
        + Complex.arg (ModularForm.eta (τ : ℂ)) ∈ Set.Ioc (-(π : ℝ)) π)
    (by
      intro _ τ hbranch
      change Complex.log (ModularForm.eta ((ModularGroup.S • τ : ℍ) : ℂ))
          - Complex.log (ModularForm.eta (τ : ℂ))
        = Complex.log ((Complex.sqrt Complex.I)⁻¹ * Complex.sqrt (τ : ℂ))
      have h := EtaCocycle.F_mod_eta_S_cocycle (fun _ : ℍ => (0 : ℂ)) τ hbranch
      have hzero :
          Complex.log (ModularForm.eta ((ModularGroup.S • τ : ℍ) : ℂ))
              - Complex.log (ModularForm.eta (τ : ℂ))
              - Complex.log ((Complex.sqrt Complex.I)⁻¹ * Complex.sqrt (τ : ℂ))
            = 0 := by
        simpa [EtaCocycle.F_mod_eta] using h
      calc
        Complex.log (ModularForm.eta ((ModularGroup.S • τ : ℍ) : ℂ))
            - Complex.log (ModularForm.eta (τ : ℂ))
            = (Complex.log (ModularForm.eta ((ModularGroup.S • τ : ℍ) : ℂ))
                - Complex.log (ModularForm.eta (τ : ℂ))
                - Complex.log ((Complex.sqrt Complex.I)⁻¹ * Complex.sqrt (τ : ℂ)))
                + Complex.log ((Complex.sqrt Complex.I)⁻¹ * Complex.sqrt (τ : ℂ)) := by ring
        _ = Complex.log ((Complex.sqrt Complex.I)⁻¹ * Complex.sqrt (τ : ℂ)) := by rw [hzero]; ring)

/-! ## Eichler carrier -/

/-- The Eichler carrier is the slash-action boundary
    `F ∣[2-k] γ - F`, packaged in the same carrier interface. -/
noncomputable def eichlerCarrier {k : ℕ}
    (data : EichlerIntegral.EichlerData k) :
    CocycleCarrier (SL(2, ℤ)) ℍ ℂ where
  transform := fun γ f τ => (f ∣[(2 - (k : ℤ))] γ) τ
  carrier := data.F
  cocycle := fun γ τ => data.periodFunction γ τ
  valid := fun _ _ => True
  map_add := by
    intro γ f g τ
    change ((f + g) ∣[(2 - (k : ℤ))] γ) τ
      = (f ∣[(2 - (k : ℤ))] γ) τ + (g ∣[(2 - (k : ℤ))] γ) τ
    rw [SlashAction.add_slash]
    rfl
  carrier_cocycle := by
    intro γ τ _
    exact congr_fun (data.periodFunction_eq_slash_sub γ).symm τ

end EML.Identities
