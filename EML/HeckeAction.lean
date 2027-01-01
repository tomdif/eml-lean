/-
  # Hecke operators and their action on Eichler cocycles

  Goal: define the classical Hecke operator `T_p` (for prime `p`) acting
  on functions `ℍ → ℂ`, prove the easy linearity property, and state
  and package the deeper compatibilities with the slash action of `SL(2, ℤ)`
  and with Eichler cocycles as explicit interface hypotheses.

  This is the bridge from cocycles to L-functions: the eigenvalues of
  `T_p` on Eichler cohomology are exactly the Hecke eigenvalues
  `a_p` appearing in the Dirichlet L-series

      L(f, s) = ∑_{n ≥ 1} a_n n^{-s}

  of a Hecke eigenform `f`.

  ## What this file delivers (concrete, now)

  • `heckePoint p a τ : ℍ` — the upper-half-plane point `(τ + a) / p`,
    constructed via the positive-real action `(1/p) •` and the real
    additive action `a +ᵥ τ` on `ℍ`. Includes a `coe_heckePoint` lemma
    computing its image in `ℂ`.

  • `heckeOp (p : ℕ) (k : ℤ) (f : ℍ → ℂ) : ℍ → ℂ` — the **Hecke operator**
    `T_p` in weight `k`:

        (T_p f)(τ) = p^{k-1} · f(p · τ) + (1/p) · ∑_{a=0}^{p-1} f((τ+a)/p).

    The convention here follows the "additive" normalization (no `p^{k-1}`
    in front of the sum); see the module docstring's `## Conventions`
    section. With a prime `p`, `p > 0` is automatic from `Nat.Prime`.

  • `heckeOp_add` — `T_p` distributes over pointwise addition.
  • `heckeOp_smul` — `T_p` commutes with complex scalar multiplication.
  • `heckeOp_zero` — `T_p 0 = 0`.
  • `heckeOpSlashIndexed` — the conceptual slash-sum formula
    `Σ_i f ∣[k] g_i` over the `p + 1` Hecke representatives.
  • `heckeOpSlashIndexed_eq_heckeOpIndexed` — the slash-sum formula is
    exactly the coefficient formula defining `heckeOp`.
  • `indexedHeckeSlashCompatibility_all` / `heckeSlashCompatibility_all` —
    the prime Diamond-Shurman slash-compatibility argument is fully proved
    for every integer weight.
  • `heckeOp_slash_commute_of_modular_prime` — `T_p` preserves the
    `SL(2,ℤ)` slash-invariant subspace for prime `p`.

  ## What this file states as interfaces

  • `heckeOp_slash_commute_one` — γ = 1 case, **fully proved**.

  • `heckeOp_slash_commute_of_modular` — a backwards-compatible wrapper
    taking `HeckeSlashCompatibility` as an explicit hypothesis. The prime
    case is discharged by `heckeOp_slash_commute_of_modular_prime`.

  • `heckeOp_period_polynomial` — `T_p` sends the period polynomial
    cocycle of a weight-`k` cusp form `f` to that of `T_p f`. This
    statement references the Eichler integral `eichlerIntegral f` which
    is being developed in a sibling file `EML/EichlerIntegral.lean`;
    here we keep the connection abstract via a hypothesis interface.
    The equivariance condition is now an explicit field of
    `EichlerRealizationPair`.

  ## What this file does NOT do

  • Define the Hecke algebra `𝕋 = ⟨T_p, T_{p^r}⟩` and its commutativity.
  • Prove the Euler product `L(f, s) = ∏_p (1 - a_p p^{-s} + p^{k-1-2s})^{-1}`
    for a Hecke eigenform.
  • Define newforms / atkin-lehner decomposition.
  • Handle composite-level Hecke operators or `U_p` operators.

  Each of these is a multi-week formalization in its own right and is
  cleanly excluded from this skeleton.

  ## Conventions

  We use the "geometric" normalization:

      (T_p f)(τ) = p^{k-1} · f(p · τ) + (1/p) · ∑_{a=0}^{p-1} f((τ+a)/p).

  Other texts use `(T_p f)(τ) = f(pτ) + p^{k-1} · (1/p) · Σ f((τ+a)/p)`,
  which differs by `p^{k-1}` overall. The two agree (up to overall scale)
  on weight-`k` modular forms because the slash action absorbs the `p^k`.
  Our convention is convenient for stating linearity without dragging
  the weight through every line.

  ## Mathlib status

  As of the toolchain shipped with this repository, Mathlib has

    • `Mathlib.NumberTheory.ModularForms.SlashActions` — the slash action
      `∣[k]` of `GL₂(ℝ)` and `SL₂(ℤ)` on `ℍ → ℂ`;
    • `Mathlib.NumberTheory.ModularForms.Bounds` — Hecke's bound on
      Fourier coefficients of cusp forms (an **estimate**, not the
      Hecke operator);
    • `Mathlib.NumberTheory.ModularForms.{Basic, Identities, Petersson,
      QExpansion, …}` — modular forms infrastructure;
    • `Mathlib.Analysis.Complex.UpperHalfPlane.Basic` — `ℍ`, the
      positive-real action `(x : {x : ℝ // 0 < x}) • τ`, and the
      additive action `(x : ℝ) +ᵥ τ`.

  Mathlib has **no Hecke operator** as of this snapshot (verified by
  `grep -rln "Hecke" Mathlib/`, which finds only Hecke's bound and
  Hecke-algebra citations in FLT). Hence we build `T_p` from scratch
  on raw `ℍ → ℂ` functions.
-/
import EML.EichlerIntegral
import EML.HeckeCosets
import Mathlib.NumberTheory.Modular
import Mathlib.NumberTheory.ModularForms.SlashActions
import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction

open UpperHalfPlane ModularGroup Complex
open scoped ModularForm MatrixGroups BigOperators

namespace EML.Identities.HeckeAction

/-- Iterate an additive endomorphism as an additive endomorphism. -/
def addHomIterate {A : Type*} [AddCommGroup A] (T : A →+ A) : ℕ → A →+ A
  | 0 => AddMonoidHom.id A
  | n + 1 => T.comp (addHomIterate T n)

@[simp]
theorem addHomIterate_zero {A : Type*} [AddCommGroup A] (T : A →+ A) :
    addHomIterate T 0 = AddMonoidHom.id A :=
  rfl

@[simp]
theorem addHomIterate_succ {A : Type*} [AddCommGroup A]
    (T : A →+ A) (n : ℕ) :
    addHomIterate T (n + 1) = T.comp (addHomIterate T n) :=
  rfl

/--
If an additive map intertwines two additive endomorphisms for one step, it
intertwines every finite iterate.
-/
theorem addHomIterate_intertwines
    {A C : Type*} [AddCommGroup A] [AddCommGroup C]
    (F : A →+ C) (T₁ : A →+ A) (T₂ : C →+ C)
    (hintertwine : ∀ x : A, F (T₁ x) = T₂ (F x))
    (n : ℕ) (x : A) :
    F (addHomIterate T₁ n x) =
      addHomIterate T₂ n (F x) := by
  induction n generalizing x with
  | zero =>
      rfl
  | succ n ih =>
      calc
        F (addHomIterate T₁ (n + 1) x)
            = F (T₁ (addHomIterate T₁ n x)) := rfl
        _ = T₂ (F (addHomIterate T₁ n x)) :=
            hintertwine (addHomIterate T₁ n x)
        _ = T₂ (addHomIterate T₂ n (F x)) := by rw [ih x]
        _ = addHomIterate T₂ (n + 1) (F x) := rfl

/-- Additive-hom iterates preserve equality. -/
theorem addHomIterate_eq_of_eq
    {A : Type*} [AddCommGroup A] (T : A →+ A) (n : ℕ)
    {x y : A} (hxy : x = y) :
    addHomIterate T n x = addHomIterate T n y := by
  rw [hxy]

/-- Additive-hom iterates preserve the zero class. -/
theorem addHomIterate_eq_zero_of_eq_zero
    {A : Type*} [AddCommGroup A] (T : A →+ A) (n : ℕ)
    {x : A} (hx : x = 0) :
    addHomIterate T n x = 0 := by
  rw [hx]
  exact (addHomIterate T n).map_zero

/-- Integer scalar multiplication packaged as an additive endomorphism. -/
def zsmulAddHom {A : Type*} [AddCommGroup A] (n : ℤ) : A →+ A where
  toFun := fun x => n • x
  map_zero' := by simp
  map_add' := by
    intro x y
    simp

@[simp]
theorem zsmulAddHom_apply {A : Type*} [AddCommGroup A] (n : ℤ) (x : A) :
    zsmulAddHom n x = n • x :=
  rfl

/-- Product of two additive endomorphisms as an additive endomorphism. -/
def prodMapAddHom
    {A₁ A₂ : Type*} [AddCommGroup A₁] [AddCommGroup A₂]
    (T₁ : A₁ →+ A₁) (T₂ : A₂ →+ A₂) : A₁ × A₂ →+ A₁ × A₂ where
  toFun := fun x => (T₁ x.1, T₂ x.2)
  map_zero' := by
    ext <;> simp
  map_add' := by
    intro x y
    ext <;> simp

@[simp]
theorem prodMapAddHom_apply
    {A₁ A₂ : Type*} [AddCommGroup A₁] [AddCommGroup A₂]
    (T₁ : A₁ →+ A₁) (T₂ : A₂ →+ A₂) (x : A₁ × A₂) :
    prodMapAddHom T₁ T₂ x = (T₁ x.1, T₂ x.2) :=
  rfl

/-- Iterating product dynamics is componentwise iteration. -/
theorem prodMapAddHom_iterate_apply
    {A₁ A₂ : Type*} [AddCommGroup A₁] [AddCommGroup A₂]
    (T₁ : A₁ →+ A₁) (T₂ : A₂ →+ A₂)
    (n : ℕ) (x : A₁ × A₂) :
    addHomIterate (prodMapAddHom T₁ T₂) n x =
      (addHomIterate T₁ n x.1, addHomIterate T₂ n x.2) := by
  induction n generalizing x with
  | zero =>
      rfl
  | succ n ih =>
      calc
        addHomIterate (prodMapAddHom T₁ T₂) (n + 1) x
            = prodMapAddHom T₁ T₂
                (addHomIterate (prodMapAddHom T₁ T₂) n x) := rfl
        _ = prodMapAddHom T₁ T₂
                (addHomIterate T₁ n x.1, addHomIterate T₂ n x.2) := by
              rw [ih x]
        _ = (addHomIterate T₁ (n + 1) x.1,
              addHomIterate T₂ (n + 1) x.2) := rfl

/-- Integer scaling on a product is the product of integer scalings. -/
theorem zsmulAddHom_prod_eq_prodMapAddHom
    {A₁ A₂ : Type*} [AddCommGroup A₁] [AddCommGroup A₂]
    (n : ℤ) :
    (zsmulAddHom n : A₁ × A₂ →+ A₁ × A₂) =
      prodMapAddHom (zsmulAddHom n : A₁ →+ A₁)
        (zsmulAddHom n : A₂ →+ A₂) := by
  ext x <;> rfl

/-- Iterating integer scaling on a product is componentwise iteration. -/
theorem zsmulAddHom_prod_iterate_apply
    {A₁ A₂ : Type*} [AddCommGroup A₁] [AddCommGroup A₂]
    (n : ℤ) (m : ℕ) (x : A₁ × A₂) :
    addHomIterate (zsmulAddHom n : A₁ × A₂ →+ A₁ × A₂) m x =
      (addHomIterate (zsmulAddHom n : A₁ →+ A₁) m x.1,
        addHomIterate (zsmulAddHom n : A₂ →+ A₂) m x.2) := by
  rw [zsmulAddHom_prod_eq_prodMapAddHom n]
  exact prodMapAddHom_iterate_apply
    (zsmulAddHom n : A₁ →+ A₁) (zsmulAddHom n : A₂ →+ A₂) m x

/-! ## Building the point `(τ + a) / p` in `ℍ` -/

/-- The upper-half-plane point `(τ + a) / p`, for a prime `p`. Constructed
    as `(1/p) • (a +ᵥ τ)` using Mathlib's positive-real action and real
    additive action on `ℍ`.

    The argument `hp : 0 < p` is the positivity hypothesis needed by
    `posRealAction`; with `p` prime this is automatic via `Nat.Prime.pos`. -/
noncomputable def heckePoint (p : ℕ) (hp : 0 < p) (a : ℕ) (τ : ℍ) : ℍ :=
  (⟨(1 : ℝ) / p, by
      have : (0 : ℝ) < p := by exact_mod_cast hp
      positivity⟩ : {x : ℝ // 0 < x}) • ((a : ℝ) +ᵥ τ)

/-- The complex value of `heckePoint p hp a τ` is `(τ + a)/p`. -/
theorem coe_heckePoint (p : ℕ) (hp : 0 < p) (a : ℕ) (τ : ℍ) :
    ((heckePoint p hp a τ : ℍ) : ℂ) = ((τ : ℂ) + a) / p := by
  unfold heckePoint
  simp only [coe_pos_real_smul, coe_vadd]
  -- ((1/p) : ℝ) • ((a : ℝ) + (τ : ℂ)) = ((τ : ℂ) + a) / p
  rw [Complex.real_smul]
  push_cast
  field_simp
  ring

/-! ## The Hecke operator -/

/-- The positive-real lift of a natural number `p` with positivity proof,
    suitable for the positive-real action `{x : ℝ // 0 < x} • τ` on `ℍ`. -/
noncomputable def posReal (p : ℕ) (hp : 0 < p) : {x : ℝ // 0 < x} :=
  ⟨(p : ℝ), by exact_mod_cast hp⟩

/-- The **Hecke operator** `T_p` in weight `k`, acting on raw functions
    `ℍ → ℂ`:

        (T_p f)(τ) = p^{k-1} · f(p · τ) + (1/p) · ∑_{a=0}^{p-1} f((τ+a)/p).

    Here `p · τ` is the positive-real-scalar action of `p : ℝ_{>0}` on
    `τ : ℍ`, and `(τ+a)/p` is `heckePoint p hp a τ`.

    No modularity hypothesis on `f` is required to *define* `T_p f`; the
    sense in which `T_p` preserves modular forms is a separate property,
    stated below as `heckeOp_slash_commute_of_modular`. -/
noncomputable def heckeOp (p : ℕ) (hp : 0 < p) (k : ℤ) (f : ℍ → ℂ) : ℍ → ℂ :=
  fun τ =>
    (p : ℂ) ^ (k - 1) * f (posReal p hp • τ)
      + (1 / (p : ℂ)) * ∑ a ∈ Finset.range p, f (heckePoint p hp a τ)

/-! ## Indexed form matching the coset representatives -/

/--
The upper-half-plane point attached to the indexed Hecke representative.

`none` is the infinite representative `[[p,0],[0,1]]`, giving `p • τ`.
`some a` is the finite representative `[[1,a],[0,p]]`, giving `(τ+a)/p`.
-/
noncomputable def heckeIndexPoint (p : ℕ) (hp : 0 < p) : Option (Fin p) → ℍ → ℍ
  | none, τ => posReal p hp • τ
  | some a, τ => heckePoint p hp (a : ℕ) τ

/-- The coefficient of each indexed term in the chosen normalization of `T_p`. -/
noncomputable def heckeIndexCoeff (p : ℕ) (k : ℤ) : Option (Fin p) → ℂ
  | none => (p : ℂ) ^ (k - 1)
  | some _ => 1 / (p : ℂ)

/-- The finite Hecke representative `[[1,a],[0,p]]` as a positive determinant real `GL` matrix. -/
noncomputable def finiteRepGLPos (p : ℕ) (hp : 0 < p) (a : ℕ) : GL(2, ℝ)⁺ :=
  ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero (!![1, (a : ℝ); 0, (p : ℝ)]) (by
      rw [Matrix.det_fin_two_of]
      norm_num
      exact_mod_cast hp.ne'), by
    rw [Matrix.mem_glpos]
    simpa only [Matrix.GeneralLinearGroup.val_det_apply,
      Matrix.GeneralLinearGroup.val_mkOfDetNeZero, Matrix.det_fin_two_of,
      one_mul, mul_zero, sub_zero, Nat.cast_pos] using hp⟩

/-- The infinite Hecke representative `[[p,0],[0,1]]` as a positive determinant real `GL` matrix. -/
noncomputable def infinityRepGLPos (p : ℕ) (hp : 0 < p) : GL(2, ℝ)⁺ :=
  ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero (!![(p : ℝ), 0; 0, 1]) (by
      rw [Matrix.det_fin_two_of]
      norm_num
      exact_mod_cast hp.ne'), by
    rw [Matrix.mem_glpos]
    simpa only [Matrix.GeneralLinearGroup.val_det_apply,
      Matrix.GeneralLinearGroup.val_mkOfDetNeZero, Matrix.det_fin_two_of,
      mul_one, mul_zero, sub_zero, Nat.cast_pos] using hp⟩

/-- The indexed Hecke representative as a positive determinant real `GL` matrix. -/
noncomputable def heckeIndexGLPosRep (p : ℕ) (hp : 0 < p) : Option (Fin p) → GL(2, ℝ)⁺
  | none => infinityRepGLPos p hp
  | some a => finiteRepGLPos p hp (a : ℕ)

theorem finiteRepGLPos_smul (p : ℕ) (hp : 0 < p) (a : ℕ) (τ : ℍ) :
    (((finiteRepGLPos p hp a : GL(2, ℝ)⁺) : GL (Fin 2) ℝ) • τ : ℍ) =
      heckePoint p hp a τ := by
  ext
  rw [UpperHalfPlane.coe_smul_of_det_pos]
  · rw [coe_heckePoint]
    simp [finiteRepGLPos, UpperHalfPlane.num, UpperHalfPlane.denom]
  · exact (Matrix.mem_glpos _).mp (finiteRepGLPos p hp a).prop

theorem infinityRepGLPos_smul (p : ℕ) (hp : 0 < p) (τ : ℍ) :
    (((infinityRepGLPos p hp : GL(2, ℝ)⁺) : GL (Fin 2) ℝ) • τ : ℍ) =
      posReal p hp • τ := by
  ext
  rw [UpperHalfPlane.coe_smul_of_det_pos]
  · simp [infinityRepGLPos, posReal, UpperHalfPlane.num, UpperHalfPlane.denom]
  · exact (Matrix.mem_glpos _).mp (infinityRepGLPos p hp).prop

theorem heckeIndexGLPosRep_smul
    (p : ℕ) (hp : 0 < p) (i : Option (Fin p)) (τ : ℍ) :
    (((heckeIndexGLPosRep p hp i : GL(2, ℝ)⁺) : GL (Fin 2) ℝ) • τ : ℍ) =
      heckeIndexPoint p hp i τ := by
  cases i with
  | none =>
      exact infinityRepGLPos_smul p hp τ
  | some a =>
      exact finiteRepGLPos_smul p hp (a : ℕ) τ

/-- The indexed Hecke representative as a raw real `GL` matrix for slash actions. -/
noncomputable def heckeIndexGLRep (p : ℕ) (hp : 0 < p) (i : Option (Fin p)) :
    GL (Fin 2) ℝ :=
  ((heckeIndexGLPosRep p hp i : GL(2, ℝ)⁺) : GL (Fin 2) ℝ)

theorem heckeIndexGLPosRep_coe_matrix
    (p : ℕ) (hp : 0 < p) (i : Option (Fin p)) :
    (((heckeIndexGLPosRep p hp i : GL(2, ℝ)⁺) : GL (Fin 2) ℝ) :
        Matrix (Fin 2) (Fin 2) ℝ) =
      (HeckeCosets.indexedPrimeRep p i).map (Int.castRingHom ℝ) := by
  cases i with
  | none =>
      ext r c
      fin_cases r <;> fin_cases c <;>
        simp [heckeIndexGLPosRep, infinityRepGLPos, HeckeCosets.indexedPrimeRep,
          HeckeCosets.infinityRep]
  | some a =>
      ext r c
      fin_cases r <;> fin_cases c <;>
        simp [heckeIndexGLPosRep, finiteRepGLPos, HeckeCosets.indexedPrimeRep,
          HeckeCosets.finiteRep]

/--
The integer left-equivalence from `EML.HeckeCosets` lifts to the real
positive-determinant `GL` representatives used by the analytic Hecke action.
-/
theorem heckeIndexGLPosRep_rightTarget_left_equiv
    (p : ℕ) (hp : 0 < p) (hprime : p.Prime)
    (i : Option (Fin p)) (γ : SL(2, ℤ)) :
    ∃ δ : SL(2, ℤ),
      (δ : GL(2, ℝ)⁺) * (heckeIndexGLPosRep p hp i * (γ : GL(2, ℝ)⁺)) =
        heckeIndexGLPosRep p hp
          (HeckeCosets.indexedPrimeRepRightTargetIndex p hprime i γ) := by
  rcases HeckeCosets.indexedPrimeRepRightTargetIndex_spec p hprime i γ with ⟨δ, hδ⟩
  refine ⟨δ, ?_⟩
  apply Subtype.ext
  apply Units.ext
  have hδR :=
    congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M.map (Int.castRingHom ℝ)) hδ
  change ((↑δ * (HeckeCosets.indexedPrimeRep p i * ↑γ)).map (Int.castRingHom ℝ)) =
      (HeckeCosets.indexedPrimeRep p
        (HeckeCosets.indexedPrimeRepRightTargetIndex p hprime i γ)).map
          (Int.castRingHom ℝ) at hδR
  rw [Matrix.map_mul, Matrix.map_mul] at hδR
  simpa [heckeIndexGLPosRep_coe_matrix, Matrix.GeneralLinearGroup.coe_mul,
    Matrix.SpecialLinearGroup.mapGL_coe_matrix, Matrix.mul_assoc] using hδR

/--
Action-level form of `heckeIndexGLPosRep_rightTarget_left_equiv`: after left
normalization by some `δ ∈ SL(2,ℤ)`, the right-translated representative acts
on `ℍ` as the target indexed Hecke representative.
-/
theorem heckeIndexGLPosRep_rightTarget_smul
    (p : ℕ) (hp : 0 < p) (hprime : p.Prime)
    (i : Option (Fin p)) (γ : SL(2, ℤ)) :
    ∃ δ : SL(2, ℤ), ∀ τ : ℍ,
      ((((δ : GL(2, ℝ)⁺) * (heckeIndexGLPosRep p hp i * (γ : GL(2, ℝ)⁺))) :
          GL(2, ℝ)⁺) : GL (Fin 2) ℝ) • τ =
        heckeIndexPoint p hp
          (HeckeCosets.indexedPrimeRepRightTargetIndex p hprime i γ) τ := by
  rcases heckeIndexGLPosRep_rightTarget_left_equiv p hp hprime i γ with ⟨δ, hδ⟩
  refine ⟨δ, ?_⟩
  intro τ
  rw [hδ]
  exact heckeIndexGLPosRep_smul p hp
    (HeckeCosets.indexedPrimeRepRightTargetIndex p hprime i γ) τ

/--
Nested-action form of the same result. This is the shape used in the
slash-action argument: a left `SL(2,ℤ)` action normalizes the right-translated
Hecke representative to the target indexed representative.
-/
theorem heckeIndexGLPosRep_rightTarget_smul_nested
    (p : ℕ) (hp : 0 < p) (hprime : p.Prime)
    (i : Option (Fin p)) (γ : SL(2, ℤ)) :
    ∃ δ : SL(2, ℤ), ∀ τ : ℍ,
      (((δ : GL(2, ℝ)⁺) : GL (Fin 2) ℝ) •
          (((heckeIndexGLPosRep p hp i * (γ : GL(2, ℝ)⁺)) :
              GL(2, ℝ)⁺) : GL (Fin 2) ℝ) • τ : ℍ) =
        heckeIndexPoint p hp
          (HeckeCosets.indexedPrimeRepRightTargetIndex p hprime i γ) τ := by
  rcases heckeIndexGLPosRep_rightTarget_smul p hp hprime i γ with ⟨δ, hδ⟩
  refine ⟨δ, ?_⟩
  intro τ
  simpa [mul_smul] using hδ τ

/--
Group-level cancellation form in `GL₂(ℝ)⁺`: the right-translated indexed
representative is the target representative preceded by the inverse left
normalizer.
-/
theorem heckeIndexGLPosRep_rightTarget_left_cancel
    (p : ℕ) (hp : 0 < p) (hprime : p.Prime)
    (i : Option (Fin p)) (γ : SL(2, ℤ)) :
    ∃ δ : SL(2, ℤ),
      heckeIndexGLPosRep p hp i * (γ : GL(2, ℝ)⁺) =
        ((δ⁻¹ : SL(2, ℤ)) : GL(2, ℝ)⁺) *
          heckeIndexGLPosRep p hp
            (HeckeCosets.indexedPrimeRepRightTargetIndex p hprime i γ) := by
  rcases heckeIndexGLPosRep_rightTarget_left_equiv p hp hprime i γ with ⟨δ, hδ⟩
  refine ⟨δ, ?_⟩
  have hδinv :
      ((δ⁻¹ : SL(2, ℤ)) : GL(2, ℝ)⁺) = (δ : GL(2, ℝ)⁺)⁻¹ := by
    change ModularGroup.coeHom (δ⁻¹) = (ModularGroup.coeHom δ)⁻¹
    rw [map_inv]
  calc
    heckeIndexGLPosRep p hp i * (γ : GL(2, ℝ)⁺)
        = 1 * (heckeIndexGLPosRep p hp i * (γ : GL(2, ℝ)⁺)) := by simp
    _ = ((δ⁻¹ : SL(2, ℤ)) : GL(2, ℝ)⁺) *
          ((δ : GL(2, ℝ)⁺) *
            (heckeIndexGLPosRep p hp i * (γ : GL(2, ℝ)⁺))) := by
        rw [hδinv]
        simp
    _ = ((δ⁻¹ : SL(2, ℤ)) : GL(2, ℝ)⁺) *
          heckeIndexGLPosRep p hp
            (HeckeCosets.indexedPrimeRepRightTargetIndex p hprime i γ) := by
        rw [hδ]

/--
Raw-`GL` cancellation form for slash actions.
-/
theorem heckeIndexGLRep_rightTarget_cancel
    (p : ℕ) (hp : 0 < p) (hprime : p.Prime)
    (i : Option (Fin p)) (γ : SL(2, ℤ)) :
    ∃ δ : SL(2, ℤ),
      heckeIndexGLRep p hp i * (γ : GL (Fin 2) ℝ) =
        (δ⁻¹ : GL (Fin 2) ℝ) *
          heckeIndexGLRep p hp
            (HeckeCosets.indexedPrimeRepRightTargetIndex p hprime i γ) := by
  rcases heckeIndexGLPosRep_rightTarget_left_cancel p hp hprime i γ with ⟨δ, hδ⟩
  refine ⟨δ, ?_⟩
  have hraw := congrArg (fun g : GL(2, ℝ)⁺ => (g : GL (Fin 2) ℝ)) hδ
  have hδraw :
      (((δ⁻¹ : SL(2, ℤ)) : GL(2, ℝ)⁺) : GL (Fin 2) ℝ) =
        ((δ : GL (Fin 2) ℝ)⁻¹) := by
    have hpos := congrArg (fun g : GL(2, ℝ)⁺ => (g : GL (Fin 2) ℝ))
      (map_inv ModularGroup.coeHom δ)
    simpa using hpos
  simpa [heckeIndexGLRep, hδraw] using hraw

/--
Cancelling the normalizing left factor: the right-translated indexed
representative acts as the target representative followed by `δ⁻¹`.
-/
theorem heckeIndexGLPosRep_rightTarget_smul_cancel
    (p : ℕ) (hp : 0 < p) (hprime : p.Prime)
    (i : Option (Fin p)) (γ : SL(2, ℤ)) :
    ∃ δ : SL(2, ℤ), ∀ τ : ℍ,
      ((((heckeIndexGLPosRep p hp i * (γ : GL(2, ℝ)⁺)) :
          GL(2, ℝ)⁺) : GL (Fin 2) ℝ) • τ : ℍ) =
        (δ⁻¹ : SL(2, ℤ)) •
          heckeIndexPoint p hp
            (HeckeCosets.indexedPrimeRepRightTargetIndex p hprime i γ) τ := by
  rcases heckeIndexGLPosRep_rightTarget_left_cancel p hp hprime i γ with ⟨δ, hδ⟩
  refine ⟨δ, ?_⟩
  intro τ
  have hδinv :
      ((δ⁻¹ : SL(2, ℤ)) : GL(2, ℝ)⁺) = (δ : GL(2, ℝ)⁺)⁻¹ := by
    change ModularGroup.coeHom (δ⁻¹) = (ModularGroup.coeHom δ)⁻¹
    rw [map_inv]
  have hδGL : (((δ : GL(2, ℝ)⁺) : GL (Fin 2) ℝ)) = (δ : GL (Fin 2) ℝ) := rfl
  rw [hδ]
  simp [mul_smul, heckeIndexGLPosRep_smul, hδinv, hδGL]

/--
Point-level cancellation form, phrased directly in terms of
`heckeIndexPoint`. This is the exact input needed to reindex the
weight-zero Hecke sum.
-/
theorem heckeIndexPoint_rightTarget_smul_cancel
    (p : ℕ) (hp : 0 < p) (hprime : p.Prime)
    (i : Option (Fin p)) (γ : SL(2, ℤ)) :
    ∃ δ : SL(2, ℤ), ∀ τ : ℍ,
      heckeIndexPoint p hp i (γ • τ) =
        (δ⁻¹ : SL(2, ℤ)) •
          heckeIndexPoint p hp
            (HeckeCosets.indexedPrimeRepRightTargetIndex p hprime i γ) τ := by
  rcases heckeIndexGLPosRep_rightTarget_smul_cancel p hp hprime i γ with ⟨δ, hδ⟩
  refine ⟨δ, ?_⟩
  intro τ
  rw [← heckeIndexGLPosRep_smul p hp i (γ • τ)]
  simpa [mul_smul] using hδ τ

/-- At weight zero all indexed Hecke coefficients are the common scalar `1 / p`. -/
theorem heckeIndexCoeff_zero (p : ℕ) (i : Option (Fin p)) :
    heckeIndexCoeff p (0 : ℤ) i = 1 / (p : ℂ) := by
  cases i <;> simp [heckeIndexCoeff]

/--
The same Hecke operator as `heckeOp`, written as a sum over the `p + 1`
coset-representative index type from `EML.HeckeCosets`.
-/
noncomputable def heckeOpIndexed (p : ℕ) (hp : 0 < p) (k : ℤ) (f : ℍ → ℂ) :
    ℍ → ℂ :=
  fun τ => ∑ i : Option (Fin p),
    heckeIndexCoeff p k i * f (heckeIndexPoint p hp i τ)

/-- The indexed coset-representative formula is definitionally the same Hecke operator. -/
theorem heckeOpIndexed_eq_heckeOp
    (p : ℕ) (hp : 0 < p) (k : ℤ) (f : ℍ → ℂ) :
    heckeOpIndexed p hp k f = heckeOp p hp k f := by
  funext τ
  rw [heckeOpIndexed, heckeOp]
  rw [Fintype.sum_option]
  simp only [heckeIndexCoeff, heckeIndexPoint]
  rw [← Finset.mul_sum]
  exact congrArg
    (fun x : ℂ => (p : ℂ) ^ (k - 1) * f (posReal p hp • τ) + x)
    (congrArg ((HMul.hMul (1 / (p : ℂ))) : ℂ → ℂ)
      (Fin.sum_univ_eq_sum_range (fun a : ℕ => f (heckePoint p hp a τ)) p))

/--
Reindexing identity for the indexed Hecke sum, using the formal coset
permutation from `EML.HeckeCosets`.
-/
theorem heckeOpIndexed_reindex_sum
    (p : ℕ) (hp : 0 < p) (hprime : p.Prime)
    (k : ℤ) (f : ℍ → ℂ) (τ : ℍ) (γ : SL(2, ℤ)) :
    (∑ i : Option (Fin p),
      heckeIndexCoeff p k
          (HeckeCosets.indexedPrimeRepRightTargetIndex p hprime i γ)
        * f (heckeIndexPoint p hp
          (HeckeCosets.indexedPrimeRepRightTargetIndex p hprime i γ) τ)) =
      ∑ i : Option (Fin p), heckeIndexCoeff p k i * f (heckeIndexPoint p hp i τ) := by
  exact HeckeCosets.indexedPrimeRepRightTargetIndex_sum_comp p hprime γ
    (fun i : Option (Fin p) => heckeIndexCoeff p k i * f (heckeIndexPoint p hp i τ))

theorem heckeOpIndexed_reindex_apply
    (p : ℕ) (hp : 0 < p) (hprime : p.Prime)
    (k : ℤ) (f : ℍ → ℂ) (τ : ℍ) (γ : SL(2, ℤ)) :
    (∑ i : Option (Fin p),
      heckeIndexCoeff p k
          (HeckeCosets.indexedPrimeRepRightTargetIndex p hprime i γ)
        * f (heckeIndexPoint p hp
          (HeckeCosets.indexedPrimeRepRightTargetIndex p hprime i γ) τ)) =
      heckeOpIndexed p hp k f τ := by
  rw [heckeOpIndexed_reindex_sum p hp hprime k f τ γ]
  rfl

/-! ## Slash-sum form of the Hecke operator -/

/--
The representative-indexed Hecke sum written directly as a sum of weight-`k`
slash translates by the real `GL` representatives.

This is the invariant conceptual form:

`Σ_i f ∣[k] g_i`, where `g_i` runs over the `p + 1` prime Hecke coset
representatives.
-/
noncomputable def heckeOpSlashIndexed (p : ℕ) (hp : 0 < p) (k : ℤ)
    (f : ℍ → ℂ) : ℍ → ℂ :=
  ∑ i : Option (Fin p), f ∣[k] heckeIndexGLRep p hp i

/--
Each slash-sum term is exactly the corresponding coefficient-form Hecke term.
For the finite representatives this is the identity
`p^(k-1) * p^(-k) = p^(-1)`.
-/
theorem heckeIndexGLRep_slash_apply
    (p : ℕ) (hp : 0 < p) (k : ℤ) (f : ℍ → ℂ)
    (i : Option (Fin p)) (τ : ℍ) :
    (f ∣[k] heckeIndexGLRep p hp i) τ =
      heckeIndexCoeff p k i * f (heckeIndexPoint p hp i τ) := by
  cases i with
  | none =>
      rw [ModularForm.slash_apply]
      simp only [heckeIndexGLRep, heckeIndexGLPosRep]
      rw [infinityRepGLPos_smul]
      simp [infinityRepGLPos, heckeIndexCoeff, heckeIndexPoint, posReal,
        UpperHalfPlane.denom, UpperHalfPlane.σ, hp]
      ring_nf
  | some a =>
      rw [ModularForm.slash_apply]
      simp only [heckeIndexGLRep, heckeIndexGLPosRep]
      rw [finiteRepGLPos_smul]
      have hpC : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
      have hpow : (p : ℂ) ^ (k - 1) * ((p : ℂ) ^ k)⁻¹ = (p : ℂ)⁻¹ := by
        rw [← zpow_neg]
        rw [← zpow_add₀ hpC]
        have hExp : k - 1 + -k = (-1 : ℤ) := by ring
        rw [hExp]
        simp
      suffices
          f (heckePoint p hp (a : ℕ) τ) *
              ((p : ℂ) ^ (k - 1) * ((p : ℂ) ^ k)⁻¹) =
            (p : ℂ)⁻¹ * f (heckePoint p hp (a : ℕ) τ) by
        simpa [finiteRepGLPos, heckeIndexCoeff, heckeIndexPoint, heckePoint,
          UpperHalfPlane.denom, UpperHalfPlane.σ, hp, mul_assoc] using this
      rw [hpow]
      ring_nf

/-- The slash-sum and coefficient-indexed formulas for `T_p` coincide. -/
theorem heckeOpSlashIndexed_eq_heckeOpIndexed
    (p : ℕ) (hp : 0 < p) (k : ℤ) (f : ℍ → ℂ) :
    heckeOpSlashIndexed p hp k f = heckeOpIndexed p hp k f := by
  funext τ
  simp [heckeOpSlashIndexed, heckeOpIndexed, heckeIndexGLRep_slash_apply]

/-- Slash by a right `SL(2,ℤ)` element is raw `GL` right multiplication. -/
theorem heckeIndexGLRep_slash_right_SL
    (p : ℕ) (hp : 0 < p) (k : ℤ) (f : ℍ → ℂ)
    (i : Option (Fin p)) (γ : SL(2, ℤ)) :
    (f ∣[k] heckeIndexGLRep p hp i) ∣[k] γ =
      f ∣[k] (heckeIndexGLRep p hp i * (γ : GL (Fin 2) ℝ)) := by
  rw [ModularForm.SL_slash (f := f ∣[k] heckeIndexGLRep p hp i) (γ := γ)]
  exact (SlashAction.slash_mul k (heckeIndexGLRep p hp i)
    (γ : GL (Fin 2) ℝ) f).symm

/--
Right multiplication by `γ ∈ SL(2,ℤ)` reindexes a slash term when `f` is
slash-invariant under `SL(2,ℤ)`.
-/
theorem heckeIndexGLRep_rightTarget_slash
    (p : ℕ) (hp : 0 < p) (hprime : p.Prime)
    (k : ℤ) (f : ℍ → ℂ)
    (hf : ∀ δ : SL(2, ℤ), f ∣[k] δ = f)
    (i : Option (Fin p)) (γ : SL(2, ℤ)) :
    f ∣[k] (heckeIndexGLRep p hp i * (γ : GL (Fin 2) ℝ)) =
      f ∣[k] heckeIndexGLRep p hp
        (HeckeCosets.indexedPrimeRepRightTargetIndex p hprime i γ) := by
  rcases heckeIndexGLRep_rightTarget_cancel p hp hprime i γ with ⟨δ, hδ⟩
  rw [hδ]
  rw [SlashAction.slash_mul]
  have hδf : f ∣[k] (δ⁻¹ : GL (Fin 2) ℝ) = f := by
    have h := hf (δ⁻¹)
    rw [ModularForm.SL_slash (f := f) (γ := δ⁻¹)] at h
    simpa using h
  rw [hδf]

/--
General-weight Diamond-Shurman reindexing theorem for the slash-sum Hecke
operator. The proof is entirely formal from:

* associativity of the slash action;
* the prime-coset right-action permutation in `EML.HeckeCosets`;
* slash-invariance of `f` under the left normalizers.
-/
theorem heckeOpSlashIndexed_preserves_slash_invariance
    (p : ℕ) (hp : 0 < p) (hprime : p.Prime) (k : ℤ)
    (f : ℍ → ℂ) (hf : ∀ δ : SL(2, ℤ), f ∣[k] δ = f) :
    ∀ γ : SL(2, ℤ),
      (heckeOpSlashIndexed p hp k f) ∣[k] γ = heckeOpSlashIndexed p hp k f := by
  intro γ
  calc
    (heckeOpSlashIndexed p hp k f) ∣[k] γ
        = ∑ i : Option (Fin p),
            (f ∣[k] heckeIndexGLRep p hp i) ∣[k] γ := by
          simp [heckeOpSlashIndexed]
    _ = ∑ i : Option (Fin p),
            f ∣[k] (heckeIndexGLRep p hp i * (γ : GL (Fin 2) ℝ)) := by
          apply Finset.sum_congr rfl
          intro i _
          exact heckeIndexGLRep_slash_right_SL p hp k f i γ
    _ = ∑ i : Option (Fin p),
            f ∣[k] heckeIndexGLRep p hp
              (HeckeCosets.indexedPrimeRepRightTargetIndex p hprime i γ) := by
          apply Finset.sum_congr rfl
          intro i _
          exact heckeIndexGLRep_rightTarget_slash p hp hprime k f hf i γ
    _ = ∑ i : Option (Fin p), f ∣[k] heckeIndexGLRep p hp i := by
          exact HeckeCosets.indexedPrimeRepRightTargetIndex_sum_comp p hprime γ
            (fun i : Option (Fin p) => f ∣[k] heckeIndexGLRep p hp i)
    _ = heckeOpSlashIndexed p hp k f := by
          rfl

/-! ## A fully proved weight-zero compatibility case -/

/-- Plain point-invariance under `SL(2,ℤ)`. At weight zero this is equivalent
to slash-invariance. -/
def SLPointInvariant (f : ℍ → ℂ) : Prop :=
  ∀ γ : SL(2, ℤ), ∀ τ : ℍ, f (γ • τ) = f τ

theorem SLPointInvariant_of_slashInvariant_zero
    (f : ℍ → ℂ) (hf : ∀ γ : SL(2, ℤ), f ∣[(0 : ℤ)] γ = f) :
    SLPointInvariant f := by
  intro γ τ
  have h := congrFun (hf γ) τ
  simpa [ModularForm.SL_slash_apply] using h

/--
For weight zero, the indexed Hecke operator preserves point-invariant
functions. The proof is the formal Diamond-Shurman reindexing argument in the
case where the automorphy factors disappear and all indexed coefficients are
`1 / p`.
-/
theorem heckeOpIndexed_preserves_SLPointInvariant_zero
    (p : ℕ) (hp : 0 < p) (hprime : p.Prime)
    (f : ℍ → ℂ) (hf : SLPointInvariant f) :
    SLPointInvariant (heckeOpIndexed p hp (0 : ℤ) f) := by
  intro γ τ
  calc
    heckeOpIndexed p hp (0 : ℤ) f (γ • τ)
        = ∑ i : Option (Fin p),
            (1 / (p : ℂ)) * f (heckeIndexPoint p hp i (γ • τ)) := by
          simp [heckeOpIndexed, heckeIndexCoeff_zero]
    _ = ∑ i : Option (Fin p),
            (1 / (p : ℂ)) *
              f (heckeIndexPoint p hp
                (HeckeCosets.indexedPrimeRepRightTargetIndex p hprime i γ) τ) := by
          apply Finset.sum_congr rfl
          intro i _
          rcases heckeIndexPoint_rightTarget_smul_cancel p hp hprime i γ with ⟨δ, hδ⟩
          rw [hδ τ, hf (δ⁻¹)
            (heckeIndexPoint p hp
              (HeckeCosets.indexedPrimeRepRightTargetIndex p hprime i γ) τ)]
    _ = ∑ i : Option (Fin p),
            (1 / (p : ℂ)) * f (heckeIndexPoint p hp i τ) := by
          exact HeckeCosets.indexedPrimeRepRightTargetIndex_sum_comp p hprime γ
            (fun i : Option (Fin p) =>
              (1 / (p : ℂ)) * f (heckeIndexPoint p hp i τ))
    _ = heckeOpIndexed p hp (0 : ℤ) f τ := by
          simp [heckeOpIndexed, heckeIndexCoeff_zero]

/-! ## Easy properties: linearity -/

/-- `T_p` distributes over pointwise addition. -/
theorem heckeOp_add (p : ℕ) (hp : 0 < p) (k : ℤ) (f g : ℍ → ℂ) :
    heckeOp p hp k (f + g) = heckeOp p hp k f + heckeOp p hp k g := by
  funext τ
  simp only [heckeOp, Pi.add_apply, Finset.sum_add_distrib]
  ring

/-- `T_p` commutes with complex scalar multiplication. -/
theorem heckeOp_smul (p : ℕ) (hp : 0 < p) (k : ℤ) (c : ℂ) (f : ℍ → ℂ) :
    heckeOp p hp k (c • f) = c • heckeOp p hp k f := by
  funext τ
  simp only [heckeOp, Pi.smul_apply, smul_eq_mul]
  -- LHS: p^(k-1) * (c * f (p•τ)) + (1/p) * Σ a, c * f ((τ+a)/p)
  -- RHS: c * (p^(k-1) * f (p•τ) + (1/p) * Σ a, f ((τ+a)/p))
  rw [← Finset.mul_sum]
  ring

/-- `T_p` sends the zero function to itself. -/
theorem heckeOp_zero (p : ℕ) (hp : 0 < p) (k : ℤ) :
    heckeOp p hp k (0 : ℍ → ℂ) = 0 := by
  funext τ
  simp [heckeOp]

/-- `T_p` commutes with pointwise negation. -/
theorem heckeOp_neg (p : ℕ) (hp : 0 < p) (k : ℤ) (f : ℍ → ℂ) :
    heckeOp p hp k (-f) = -heckeOp p hp k f := by
  have h := heckeOp_smul p hp k (-1 : ℂ) f
  simpa using h

/-- `T_p` distributes over pointwise subtraction. -/
theorem heckeOp_sub (p : ℕ) (hp : 0 < p) (k : ℤ) (f g : ℍ → ℂ) :
    heckeOp p hp k (f - g) = heckeOp p hp k f - heckeOp p hp k g := by
  change heckeOp p hp k (f + -g) = heckeOp p hp k f - heckeOp p hp k g
  rw [heckeOp_add, heckeOp_neg]
  rfl

/-- `T_p` is additive: `T_p(f + g) τ = T_p f τ + T_p g τ` pointwise. This
    is the `funext`'d form of `heckeOp_add`. -/
theorem heckeOp_add_apply (p : ℕ) (hp : 0 < p) (k : ℤ) (f g : ℍ → ℂ) (τ : ℍ) :
    heckeOp p hp k (f + g) τ = heckeOp p hp k f τ + heckeOp p hp k g τ := by
  rw [heckeOp_add]; rfl

/-! ## Deep properties as explicit interfaces

These theorems are the mathematically substantial content of Hecke
theory. This file exposes the unavailable coset and Eichler-analytic
inputs as hypotheses, then proves the local statements from those
interfaces. -/

/-! ### Important correction (2026-05-12)

The originally stated bare equality

    (heckeOp p hp k f) ∣[k] γ = heckeOp p hp k (f ∣[k] γ)

for **arbitrary** `f : ℍ → ℂ` is **FALSE**. A concrete numerical counter-example:
with `p = 2`, `k = 0`, `γ = T = ((1,1),(0,1))`, `f(z) = z²`, `τ = 3`,

    LHS = (T_2 f) ∣[0] T  at τ  =  297/8 = 37.125
    RHS = T_2 (f ∣[0] T)  at τ  =  257/8 = 32.125

(numerically verified). The two sides differ unless `f` is itself slash-invariant
under `Γ = SL(2, ℤ)`; the standard statement (Diamond–Shurman Prop. 5.2.1) is
"T_p **preserves** the space of weight-`k` modular forms", which requires `f`
to be modular up front. We restate accordingly. -/

/-- **Trivial base case** (γ = 1, fully proved). The Hecke operator commutes
    with the slash action of the identity element. This is a sanity-check
    fully provable from `SlashAction.slash_one`. -/
theorem heckeOp_slash_commute_one (p : ℕ) (hp : 0 < p) (k : ℤ) (f : ℍ → ℂ) :
    (heckeOp p hp k f) ∣[k] (1 : SL(2, ℤ)) = heckeOp p hp k (f ∣[k] (1 : SL(2, ℤ))) := by
  rw [SlashAction.slash_one, SlashAction.slash_one]

/-- Interface for the coset-decomposition theorem that Hecke operators preserve
slash-invariant functions.

The arithmetic representative decomposition, finite-index right action, and
sum reindexing are now formalized in `EML.HeckeCosets` and connected to
`heckeOp` through `heckeOpIndexed`. This predicate remains the analytic
boundary: it packages the slash-action algebra needed to turn that finite
reindexing into invariance of `T_p f`. -/
def HeckeSlashCompatibility (p : ℕ) (hp : 0 < p) (k : ℤ) : Prop :=
  ∀ (f : ℍ → ℂ), (∀ δ : SL(2, ℤ), f ∣[k] δ = f) →
    ∀ γ : SL(2, ℤ), (heckeOp p hp k f) ∣[k] γ = heckeOp p hp k f

/--
The same compatibility boundary expressed in the indexed coset-representative
formula. This is the preferred target for future work because its sum has the
same `Option (Fin p)` index type as the formal Diamond-Shurman permutation.
-/
def IndexedHeckeSlashCompatibility (p : ℕ) (hp : 0 < p) (k : ℤ) : Prop :=
  ∀ (f : ℍ → ℂ), (∀ δ : SL(2, ℤ), f ∣[k] δ = f) →
    ∀ γ : SL(2, ℤ), (heckeOpIndexed p hp k f) ∣[k] γ = heckeOpIndexed p hp k f

theorem heckeSlashCompatibility_of_indexed
    (p : ℕ) (hp : 0 < p) (k : ℤ)
    (hcompat : IndexedHeckeSlashCompatibility p hp k) :
    HeckeSlashCompatibility p hp k := by
  intro f hf γ
  rw [← heckeOpIndexed_eq_heckeOp p hp k f]
  exact hcompat f hf γ

theorem indexedHeckeSlashCompatibility_of_unindexed
    (p : ℕ) (hp : 0 < p) (k : ℤ)
    (hcompat : HeckeSlashCompatibility p hp k) :
    IndexedHeckeSlashCompatibility p hp k := by
  intro f hf γ
  rw [heckeOpIndexed_eq_heckeOp p hp k f]
  exact hcompat f hf γ

/--
The coefficient-indexed Hecke operator satisfies the Diamond-Shurman
slash-compatibility theorem for every integer weight.
-/
theorem indexedHeckeSlashCompatibility_all
    (p : ℕ) (hp : 0 < p) (hprime : p.Prime) (k : ℤ) :
    IndexedHeckeSlashCompatibility p hp k := by
  intro f hf γ
  have hslash :=
    heckeOpSlashIndexed_preserves_slash_invariance p hp hprime k f hf γ
  simpa [heckeOpSlashIndexed_eq_heckeOpIndexed p hp k f] using hslash

/-- The unindexed coefficient formula satisfies Hecke slash-compatibility in all weights. -/
theorem heckeSlashCompatibility_all
    (p : ℕ) (hp : 0 < p) (hprime : p.Prime) (k : ℤ) :
    HeckeSlashCompatibility p hp k :=
  heckeSlashCompatibility_of_indexed p hp k
    (indexedHeckeSlashCompatibility_all p hp hprime k)

/--
The indexed Diamond-Shurman compatibility is fully proved in weight zero.
Here the automorphy factors vanish and the indexed coefficients are all
`1 / p`, so the formal coset permutation from `EML.HeckeCosets` reindexes the
sum directly.
-/
theorem indexedHeckeSlashCompatibility_zero
    (p : ℕ) (hp : 0 < p) (hprime : p.Prime) :
    IndexedHeckeSlashCompatibility p hp (0 : ℤ) := by
  intro f hf γ
  funext τ
  have hpoint :=
    heckeOpIndexed_preserves_SLPointInvariant_zero p hp hprime f
      (SLPointInvariant_of_slashInvariant_zero f hf) γ τ
  simpa [ModularForm.SL_slash_apply] using hpoint

/-- The unindexed weight-zero Hecke compatibility, obtained from the indexed form. -/
theorem heckeSlashCompatibility_zero
    (p : ℕ) (hp : 0 < p) (hprime : p.Prime) :
    HeckeSlashCompatibility p hp (0 : ℤ) :=
  heckeSlashCompatibility_of_indexed p hp (0 : ℤ)
    (indexedHeckeSlashCompatibility_zero p hp hprime)

/-- **Hecke commutes with the slash action, on slash-invariant functions.**
    For every prime `p`, weight `k`, function `f : ℍ → ℂ` **satisfying
    `f ∣[k] δ = f` for every `δ ∈ SL(2, ℤ)`**, and every `γ ∈ SL(2, ℤ)`,

        (T_p f) ∣[k] γ = T_p (f ∣[k] γ).

    Because the modularity hypothesis already forces `f ∣[k] γ = f`, this
    statement is equivalent to `(T_p f) ∣[k] γ = T_p f`, i.e. `T_p f` is
    slash-invariant. The non-trivial content is the *implication
    "f modular ⇒ T_p f modular"*: see `heckeOp_preserves_slash_invariance`
    below for the corollary statement.

    **Proof outline** (Diamond–Shurman, *A First Course in Modular Forms*,
    Prop. 5.2.1): rewrite both sides as a sum over the coset space
    `Γ \ M_p` where `M_p = {γ ∈ M₂(ℤ) : det γ = p}`. The matrices
    `((1,a),(0,p))` for `a = 0,…,p-1` together with `((p,0),(0,1))` form
    a complete set of coset representatives. After the reindexing
    `M_i γ = γ_i · M_{π(i)}` (right-action of `γ` on cosets), each
    `f ∣[k] (γ_i · M_{π(i)}) = (f ∣[k] γ_i) ∣[k] M_{π(i)} = f ∣[k] M_{π(i)}`
    by the modularity hypothesis — and the sum re-collects to `T_p f`.

    The theorem below keeps the old explicit-compatibility-hypothesis shape.
    The prime case is now fully discharged by
    `heckeOp_slash_commute_of_modular_prime`, using the formal coset
    permutation, the `GL₂(ℝ)⁺` lift, slash associativity, and the
    slash-sum/coefficient identification. -/
theorem heckeOp_slash_commute_of_modular (p : ℕ) (hp : 0 < p) (_hp_prime : p.Prime)
    (k : ℤ) (hcompat : HeckeSlashCompatibility p hp k)
    (f : ℍ → ℂ) (hf : ∀ δ : SL(2, ℤ), f ∣[k] δ = f)
    (γ : SL(2, ℤ)) :
    (heckeOp p hp k f) ∣[k] γ = heckeOp p hp k (f ∣[k] γ) := by
  rw [hf γ]
  exact hcompat f hf γ

/--
Fully proved prime-level Hecke slash-commutation theorem, using the formal
coset decomposition and slash-sum/coefficient identification above.
-/
theorem heckeOp_slash_commute_of_modular_prime
    (p : ℕ) (hp : 0 < p) (hp_prime : p.Prime)
    (k : ℤ) (f : ℍ → ℂ) (hf : ∀ δ : SL(2, ℤ), f ∣[k] δ = f)
    (γ : SL(2, ℤ)) :
    (heckeOp p hp k f) ∣[k] γ = heckeOp p hp k (f ∣[k] γ) :=
  heckeOp_slash_commute_of_modular p hp hp_prime k
    (heckeSlashCompatibility_all p hp hp_prime k) f hf γ

/-- **Hecke preserves modular invariance.** If `f` is invariant under
    `∣[k] γ` for every `γ ∈ SL(2, ℤ)`, so is `T_p f`. Corollary of
    `heckeOp_slash_commute_of_modular`. -/
theorem heckeOp_preserves_slash_invariance
    (p : ℕ) (hp : 0 < p) (_hp_prime : p.Prime) (k : ℤ)
    (hcompat : HeckeSlashCompatibility p hp k) (f : ℍ → ℂ)
    (hf : ∀ γ : SL(2, ℤ), f ∣[k] γ = f) :
    ∀ γ : SL(2, ℤ), (heckeOp p hp k f) ∣[k] γ = heckeOp p hp k f := by
  intro γ
  exact hcompat f hf γ

/--
Fully proved prime-level preservation of slash-invariance by `T_p`.
-/
theorem heckeOp_preserves_slash_invariance_prime
    (p : ℕ) (hp : 0 < p) (hp_prime : p.Prime) (k : ℤ)
    (f : ℍ → ℂ) (hf : ∀ γ : SL(2, ℤ), f ∣[k] γ = f) :
    ∀ γ : SL(2, ℤ), (heckeOp p hp k f) ∣[k] γ = heckeOp p hp k f :=
  heckeOp_preserves_slash_invariance p hp hp_prime k
    (heckeSlashCompatibility_all p hp hp_prime k) f hf

/-! ## Action on Eichler cocycles (interface)

We bridge the algebraic period-function cocycles from `EML.EichlerIntegral`
to the Hecke action developed above. The remaining analytic theorem is the
Manin/Eichler statement that the concrete integral realization is
Hecke-equivariant. -/

/-- Abstract interface for the Eichler period-polynomial cocycle of a
    cusp form. In the full theory, `periodPoly k f γ τ` is a polynomial
    in `τ` of degree `≤ k - 2`, obtained as the difference

        (E_f ∣[2 - k] γ)(τ) − E_f(τ)

    where `E_f` is an Eichler integral of `f` (any antiderivative of
    `f` for the `(k-1)`-fold differential operator, with cusp boundary
    conditions). The companion file `EML/EichlerIntegral.lean` (in
    parallel development) is expected to produce a concrete realization.

    Here we keep it abstract: any function with the cocycle property
    `c(γδ) = c(γ) ∣[2-k] δ + c(δ)` will do. -/
structure EichlerCocycle (k : ℤ) where
  /-- The 1-cochain γ ↦ (γ-translate of the Eichler integral − itself). -/
  c : SL(2, ℤ) → ℍ → ℂ
  /-- 1-cocycle identity in weight `2 - k`. -/
  cocycle : ∀ (γ δ : SL(2, ℤ)), c (γ * δ) = c γ ∣[2 - k] δ + c δ

namespace EichlerCocycle

variable {k : ℤ}

@[ext]
theorem ext {Ψ Φ : EichlerCocycle k} (h : ∀ γ : SL(2, ℤ), Ψ.c γ = Φ.c γ) :
    Ψ = Φ := by
  cases Ψ with
  | mk c hc =>
      cases Φ with
      | mk c' hc' =>
          simp only at h
          have hc_eq : c = c' := by
            funext γ
            exact h γ
          subst c'
          rfl

instance : Zero (EichlerCocycle k) where
  zero :=
    { c := fun _ => 0
      cocycle := by
        intro γ δ
        simp }

@[simp]
theorem zero_c (γ : SL(2, ℤ)) : (0 : EichlerCocycle k).c γ = 0 :=
  rfl

instance : Add (EichlerCocycle k) where
  add Ψ Φ :=
    { c := fun γ => Ψ.c γ + Φ.c γ
      cocycle := by
        intro γ δ
        rw [Ψ.cocycle γ δ, Φ.cocycle γ δ, SlashAction.add_slash]
        ring }

@[simp]
theorem add_c (Ψ Φ : EichlerCocycle k) (γ : SL(2, ℤ)) :
    (Ψ + Φ).c γ = Ψ.c γ + Φ.c γ :=
  rfl

instance : Neg (EichlerCocycle k) where
  neg Ψ :=
    { c := fun γ => -Ψ.c γ
      cocycle := by
        intro γ δ
        rw [Ψ.cocycle γ δ, SlashAction.neg_slash]
        ring }

@[simp]
theorem neg_c (Ψ : EichlerCocycle k) (γ : SL(2, ℤ)) :
    (-Ψ).c γ = -Ψ.c γ :=
  rfl

instance : Sub (EichlerCocycle k) where
  sub Ψ Φ := Ψ + -Φ

@[simp]
theorem sub_c (Ψ Φ : EichlerCocycle k) (γ : SL(2, ℤ)) :
    (Ψ - Φ).c γ = Ψ.c γ - Φ.c γ :=
  rfl

instance : AddCommGroup (EichlerCocycle k) where
  add_assoc Ψ Φ Α := by
    ext γ τ
    simp
    abel
  zero_add Ψ := by
    ext γ τ
    simp
  add_zero Ψ := by
    ext γ τ
    simp
  neg_add_cancel Ψ := by
    ext γ τ
    simp
  add_comm Ψ Φ := by
    ext γ τ
    simp
    abel
  sub_eq_add_neg Ψ Φ := rfl
  nsmul := nsmulRec
  zsmul := zsmulRec

end EichlerCocycle

/--
The canonical function-valued Eichler boundary cocycle associated to a carrier
function `F`: `γ ↦ F ∣[2-k] γ - F`.
-/
noncomputable def boundaryEichlerCocycle (k : ℤ) (carrier : ℍ → ℂ) :
    EichlerCocycle k where
  c := fun γ => carrier ∣[2 - k] γ - carrier
  cocycle := by
    intro γ δ
    exact EichlerIntegral.slash_mul_sub carrier (2 - k) γ δ

/--
The function-valued period cocycle produced by `EichlerIntegral.EichlerData`.
This bridges the algebraic Eichler-integral file to the Hecke-action interface.
-/
noncomputable def eichlerDataCocycle {k : ℕ}
    (data : EichlerIntegral.EichlerData k) : EichlerCocycle (k : ℤ) where
  c := data.periodFunction
  cocycle := by
    intro γ δ
    exact data.periodFunction_cocycle γ δ

/-- A concrete boundary realization predicate for an abstract Eichler cocycle.

`Ψ` is realized when it is the slash-boundary of some carrier function `F`,
namely `Ψ(γ) = F ∣[2-k] γ - F`. This is the formal placeholder that was
previously represented by `True`: it does not yet assert the analytic
integral formula for `F`, but it is a genuine Eichler-boundary condition and
is strong enough to distinguish realized cocycles from arbitrary elements of
`EichlerCocycle k`. -/
def IsEichlerPeriodCocycle (k : ℤ) (_f : ℍ → ℂ) (Ψ : EichlerCocycle k) : Prop :=
  ∃ carrier : ℍ → ℂ, ∀ γ : SL(2, ℤ), Ψ.c γ = carrier ∣[2 - k] γ - carrier

/-- A boundary cocycle is realized by its defining carrier. -/
theorem boundaryEichlerCocycle_isEichlerPeriodCocycle
    (k : ℤ) (f carrier : ℍ → ℂ) :
    IsEichlerPeriodCocycle k f (boundaryEichlerCocycle k carrier) :=
  ⟨carrier, fun _ => rfl⟩

@[simp]
theorem boundaryEichlerCocycle_zero (k : ℤ) :
    boundaryEichlerCocycle k (0 : ℍ → ℂ) = 0 := by
  ext γ
  simp [boundaryEichlerCocycle]

theorem boundaryEichlerCocycle_add (k : ℤ) (F G : ℍ → ℂ) :
    boundaryEichlerCocycle k (F + G) =
      boundaryEichlerCocycle k F + boundaryEichlerCocycle k G := by
  ext γ
  simp [boundaryEichlerCocycle, SlashAction.add_slash]
  ring

theorem boundaryEichlerCocycle_neg (k : ℤ) (F : ℍ → ℂ) :
    boundaryEichlerCocycle k (-F) = -boundaryEichlerCocycle k F := by
  ext γ
  simp [boundaryEichlerCocycle, SlashAction.neg_slash]
  ring

theorem boundaryEichlerCocycle_sub (k : ℤ) (F G : ℍ → ℂ) :
    boundaryEichlerCocycle k (F - G) =
      boundaryEichlerCocycle k F - boundaryEichlerCocycle k G := by
  ext γ
  simp [sub_eq_add_neg, boundaryEichlerCocycle_add, boundaryEichlerCocycle_neg]

/-- The Eichler boundary operator as an additive homomorphism. -/
noncomputable def boundaryEichlerHom (k : ℤ) : (ℍ → ℂ) →+ EichlerCocycle k where
  toFun := boundaryEichlerCocycle k
  map_zero' := boundaryEichlerCocycle_zero k
  map_add' := boundaryEichlerCocycle_add k

@[simp]
theorem boundaryEichlerHom_apply (k : ℤ) (carrier : ℍ → ℂ) :
    boundaryEichlerHom k carrier = boundaryEichlerCocycle k carrier :=
  rfl

theorem IsEichlerPeriodCocycle_add {k : ℤ} {f g : ℍ → ℂ}
    {Ψ Φ : EichlerCocycle k}
    (hΨ : IsEichlerPeriodCocycle k f Ψ)
    (hΦ : IsEichlerPeriodCocycle k g Φ) :
    IsEichlerPeriodCocycle k (f + g) (Ψ + Φ) := by
  rcases hΨ with ⟨F, hF⟩
  rcases hΦ with ⟨G, hG⟩
  refine ⟨F + G, ?_⟩
  intro γ
  rw [EichlerCocycle.add_c, hF γ, hG γ, SlashAction.add_slash]
  ring

theorem IsEichlerPeriodCocycle_neg {k : ℤ} {f : ℍ → ℂ}
    {Ψ : EichlerCocycle k}
    (hΨ : IsEichlerPeriodCocycle k f Ψ) :
    IsEichlerPeriodCocycle k (-f) (-Ψ) := by
  rcases hΨ with ⟨F, hF⟩
  refine ⟨-F, ?_⟩
  intro γ
  rw [EichlerCocycle.neg_c, hF γ, SlashAction.neg_slash]
  ring

theorem IsEichlerPeriodCocycle_sub {k : ℤ} {f g : ℍ → ℂ}
    {Ψ Φ : EichlerCocycle k}
    (hΨ : IsEichlerPeriodCocycle k f Ψ)
    (hΦ : IsEichlerPeriodCocycle k g Φ) :
    IsEichlerPeriodCocycle k (f - g) (Ψ - Φ) := by
  simpa [sub_eq_add_neg] using IsEichlerPeriodCocycle_add hΨ
    (IsEichlerPeriodCocycle_neg hΦ)

/--
Two Eichler cocycles are cohomologous if their difference is a boundary.
This is the function-valued `H¹` equivalence relation underlying the
Eichler/Manin interface.
-/
def EichlerCohomologous {k : ℤ} (Ψ Φ : EichlerCocycle k) : Prop :=
  ∃ carrier : ℍ → ℂ, Ψ - Φ = boundaryEichlerCocycle k carrier

theorem EichlerCohomologous.refl {k : ℤ} (Ψ : EichlerCocycle k) :
    EichlerCohomologous Ψ Ψ := by
  refine ⟨0, ?_⟩
  ext γ τ
  simp [boundaryEichlerCocycle]

theorem EichlerCohomologous.symm {k : ℤ} {Ψ Φ : EichlerCocycle k}
    (h : EichlerCohomologous Ψ Φ) :
    EichlerCohomologous Φ Ψ := by
  rcases h with ⟨carrier, hcarrier⟩
  refine ⟨-carrier, ?_⟩
  rw [boundaryEichlerCocycle_neg]
  rw [← hcarrier]
  ext γ τ
  simp only [EichlerCocycle.sub_c, EichlerCocycle.neg_c, Pi.sub_apply, Pi.neg_apply]
  rw [neg_sub]

theorem EichlerCohomologous.trans {k : ℤ} {Ψ Φ Χ : EichlerCocycle k}
    (h₁ : EichlerCohomologous Ψ Φ) (h₂ : EichlerCohomologous Φ Χ) :
    EichlerCohomologous Ψ Χ := by
  rcases h₁ with ⟨carrier₁, hcarrier₁⟩
  rcases h₂ with ⟨carrier₂, hcarrier₂⟩
  refine ⟨carrier₁ + carrier₂, ?_⟩
  rw [boundaryEichlerCocycle_add]
  rw [← hcarrier₁, ← hcarrier₂]
  ext γ τ
  simp only [EichlerCocycle.sub_c, EichlerCocycle.add_c, Pi.sub_apply, Pi.add_apply]
  abel

theorem EichlerCohomologous.isEquivalence (k : ℤ) :
    Equivalence (EichlerCohomologous (k := k)) where
  refl := fun Ψ => EichlerCohomologous.refl Ψ
  symm := fun {Ψ Φ} h => EichlerCohomologous.symm (Ψ := Ψ) (Φ := Φ) h
  trans := fun {Ψ Φ Χ} h₁ h₂ =>
    EichlerCohomologous.trans (Ψ := Ψ) (Φ := Φ) (Χ := Χ) h₁ h₂

theorem EichlerCohomologous.of_eq {k : ℤ} {Ψ Φ : EichlerCocycle k}
    (h : Ψ = Φ) :
    EichlerCohomologous Ψ Φ := by
  subst h
  exact EichlerCohomologous.refl Ψ

theorem EichlerCohomologous.add {k : ℤ}
    {Ψ Φ Α Β : EichlerCocycle k}
    (h₁ : EichlerCohomologous Ψ Φ)
    (h₂ : EichlerCohomologous Α Β) :
    EichlerCohomologous (Ψ + Α) (Φ + Β) := by
  rcases h₁ with ⟨carrier₁, hcarrier₁⟩
  rcases h₂ with ⟨carrier₂, hcarrier₂⟩
  refine ⟨carrier₁ + carrier₂, ?_⟩
  rw [boundaryEichlerCocycle_add, ← hcarrier₁, ← hcarrier₂]
  ext γ τ
  simp only [EichlerCocycle.sub_c, EichlerCocycle.add_c, Pi.sub_apply, Pi.add_apply]
  abel

theorem EichlerCohomologous.neg {k : ℤ}
    {Ψ Φ : EichlerCocycle k}
    (h : EichlerCohomologous Ψ Φ) :
    EichlerCohomologous (-Ψ) (-Φ) := by
  rcases h with ⟨carrier, hcarrier⟩
  refine ⟨-carrier, ?_⟩
  rw [boundaryEichlerCocycle_neg, ← hcarrier]
  ext γ τ
  simp only [EichlerCocycle.sub_c, EichlerCocycle.neg_c, Pi.sub_apply, Pi.neg_apply]
  abel

theorem EichlerCohomologous.sub {k : ℤ}
    {Ψ Φ Α Β : EichlerCocycle k}
    (h₁ : EichlerCohomologous Ψ Φ)
    (h₂ : EichlerCohomologous Α Β) :
    EichlerCohomologous (Ψ - Α) (Φ - Β) := by
  simpa [sub_eq_add_neg] using h₁.add h₂.neg

theorem EichlerCohomologous.zero_right_iff_boundary {k : ℤ}
    (Ψ : EichlerCocycle k) :
    EichlerCohomologous Ψ 0 ↔
      ∃ carrier : ℍ → ℂ, Ψ = boundaryEichlerCocycle k carrier := by
  constructor
  · rintro ⟨carrier, hcarrier⟩
    refine ⟨carrier, ?_⟩
    rw [← hcarrier]
    ext γ τ
    simp
  · rintro ⟨carrier, hcarrier⟩
    refine ⟨carrier, ?_⟩
    rw [← hcarrier]
    ext γ τ
    simp

/-- The setoid on Eichler cocycles generated by Eichler boundaries. -/
def EichlerCohomologousSetoid (k : ℤ) : Setoid (EichlerCocycle k) where
  r := EichlerCohomologous
  iseqv := EichlerCohomologous.isEquivalence k

/-- Function-valued Eichler cohomology classes in weight `k`. -/
abbrev EichlerCohomologyClass (k : ℤ) : Type :=
  Quotient (EichlerCohomologousSetoid k)

namespace EichlerCohomologyClass

variable {k : ℤ}

/-- The cohomology class represented by an Eichler cocycle. -/
def of (Ψ : EichlerCocycle k) : EichlerCohomologyClass k :=
  Quotient.mk (EichlerCohomologousSetoid k) Ψ

theorem of_eq_of_cohomologous {Ψ Φ : EichlerCocycle k}
    (h : EichlerCohomologous Ψ Φ) :
    of Ψ = of Φ :=
  Quotient.sound h

theorem cohomologous_of_of_eq {Ψ Φ : EichlerCocycle k}
    (h : of Ψ = of Φ) :
    EichlerCohomologous Ψ Φ :=
  Quotient.exact h

theorem of_eq_iff_cohomologous {Ψ Φ : EichlerCocycle k} :
    of Ψ = of Φ ↔ EichlerCohomologous Ψ Φ :=
  ⟨cohomologous_of_of_eq, of_eq_of_cohomologous⟩

instance : Zero (EichlerCohomologyClass k) where
  zero := of 0

instance : Add (EichlerCohomologyClass k) where
  add := Quotient.map₂ (fun Ψ Φ : EichlerCocycle k => Ψ + Φ)
    (fun _ _ hΨ _ _ hΦ => EichlerCohomologous.add hΨ hΦ)

instance : Neg (EichlerCohomologyClass k) where
  neg := Quotient.map (fun Ψ : EichlerCocycle k => -Ψ)
    (fun _ _ h => EichlerCohomologous.neg h)

instance : Sub (EichlerCohomologyClass k) where
  sub := Quotient.map₂ (fun Ψ Φ : EichlerCocycle k => Ψ - Φ)
    (fun _ _ hΨ _ _ hΦ => EichlerCohomologous.sub hΨ hΦ)

@[simp]
theorem of_zero : of (0 : EichlerCocycle k) = 0 :=
  rfl

@[simp]
theorem of_add (Ψ Φ : EichlerCocycle k) :
    of (Ψ + Φ) = of Ψ + of Φ :=
  rfl

@[simp]
theorem of_neg (Ψ : EichlerCocycle k) :
    of (-Ψ) = -of Ψ :=
  rfl

@[simp]
theorem of_sub (Ψ Φ : EichlerCocycle k) :
    of (Ψ - Φ) = of Ψ - of Φ :=
  rfl

theorem eq_zero_iff_boundary (Ψ : EichlerCocycle k) :
    of Ψ = 0 ↔ ∃ carrier : ℍ → ℂ, Ψ = boundaryEichlerCocycle k carrier := by
  rw [← of_zero]
  exact of_eq_iff_cohomologous.trans
    (EichlerCohomologous.zero_right_iff_boundary Ψ)

theorem eq_zero_iff_boundaryHom_image (Ψ : EichlerCocycle k) :
    of Ψ = 0 ↔ ∃ carrier : ℍ → ℂ, boundaryEichlerHom k carrier = Ψ := by
  rw [eq_zero_iff_boundary]
  constructor
  · rintro ⟨carrier, hcarrier⟩
    exact ⟨carrier, hcarrier.symm⟩
  · rintro ⟨carrier, hcarrier⟩
    exact ⟨carrier, hcarrier.symm⟩

theorem zero_add (x : EichlerCohomologyClass k) :
    0 + x = x := by
  refine Quotient.inductionOn x ?_
  intro Ψ
  change of (0 + Ψ) = of Ψ
  apply of_eq_of_cohomologous
  apply EichlerCohomologous.of_eq
  ext γ τ
  simp

theorem add_zero (x : EichlerCohomologyClass k) :
    x + 0 = x := by
  refine Quotient.inductionOn x ?_
  intro Ψ
  change of (Ψ + 0) = of Ψ
  apply of_eq_of_cohomologous
  apply EichlerCohomologous.of_eq
  ext γ τ
  simp

theorem add_comm (x y : EichlerCohomologyClass k) :
    x + y = y + x := by
  refine Quotient.inductionOn₂ x y ?_
  intro Ψ Φ
  change of (Ψ + Φ) = of (Φ + Ψ)
  apply of_eq_of_cohomologous
  apply EichlerCohomologous.of_eq
  ext γ τ
  simp
  abel

theorem add_assoc (x y z : EichlerCohomologyClass k) :
    x + y + z = x + (y + z) := by
  refine Quotient.inductionOn x ?_
  intro Ψ
  refine Quotient.inductionOn y ?_
  intro Φ
  refine Quotient.inductionOn z ?_
  intro Α
  change of ((Ψ + Φ) + Α) = of (Ψ + (Φ + Α))
  apply of_eq_of_cohomologous
  apply EichlerCohomologous.of_eq
  ext γ τ
  simp
  abel

theorem add_left_neg (x : EichlerCohomologyClass k) :
    -x + x = 0 := by
  refine Quotient.inductionOn x ?_
  intro Ψ
  change of (-Ψ + Ψ) = 0
  rw [← of_zero]
  apply of_eq_of_cohomologous
  apply EichlerCohomologous.of_eq
  ext γ τ
  simp

theorem sub_eq_add_neg (x y : EichlerCohomologyClass k) :
    x - y = x + -y := by
  refine Quotient.inductionOn₂ x y ?_
  intro Ψ Φ
  rfl

instance : AddCommGroup (EichlerCohomologyClass k) where
  add_assoc := EichlerCohomologyClass.add_assoc
  zero_add := EichlerCohomologyClass.zero_add
  add_zero := EichlerCohomologyClass.add_zero
  neg_add_cancel := EichlerCohomologyClass.add_left_neg
  add_comm := EichlerCohomologyClass.add_comm
  sub_eq_add_neg := EichlerCohomologyClass.sub_eq_add_neg
  nsmul := nsmulRec
  zsmul := zsmulRec

@[simp]
theorem of_nsmul (n : ℕ) (Ψ : EichlerCocycle k) :
    of (n • Ψ) = n • of Ψ := by
  induction n with
  | zero =>
      simp
  | succ n ih =>
      rw [succ_nsmul, succ_nsmul, of_add, ih]

@[simp]
theorem of_zsmul (n : ℤ) (Ψ : EichlerCocycle k) :
    of (n • Ψ) = n • of Ψ := by
  cases n with
  | ofNat n =>
      exact of_nsmul n Ψ
  | negSucc n =>
      change of (-(n.succ • Ψ)) = -(n.succ • of Ψ)
      rw [of_neg, of_nsmul]

end EichlerCohomologyClass

/-! ## Relative boundary quotients

The absolute quotient above kills every function-valued boundary.  For
nontrivial period information one usually needs a refined coefficient module
or a relative/parabolic quotient.  The following interface keeps the same
cocycle algebra but quotients only by boundaries whose carriers satisfy a
chosen additive boundary condition.
-/

/-- An additive class of carriers whose Eichler boundaries are quotiented out. -/
structure EichlerBoundaryCondition (k : ℤ) where
  /-- Carriers allowed to become boundaries in the relative quotient. -/
  allowed : (ℍ → ℂ) → Prop
  /-- The zero carrier is allowed. -/
  allowed_zero : allowed 0
  /-- Allowed carriers are closed under addition. -/
  allowed_add : ∀ {F G : ℍ → ℂ}, allowed F → allowed G → allowed (F + G)
  /-- Allowed carriers are closed under negation. -/
  allowed_neg : ∀ {F : ℍ → ℂ}, allowed F → allowed (-F)

namespace EichlerBoundaryCondition

variable {k : ℤ}

theorem allowed_sub (B : EichlerBoundaryCondition k) {F G : ℍ → ℂ}
    (hF : B.allowed F) (hG : B.allowed G) :
    B.allowed (F - G) := by
  simpa [sub_eq_add_neg] using B.allowed_add hF (B.allowed_neg hG)

/-- The finest boundary condition: only the zero carrier is allowed. -/
def zeroOnly (k : ℤ) : EichlerBoundaryCondition k where
  allowed := fun F => F = 0
  allowed_zero := rfl
  allowed_add := by
    intro F G hF hG
    rw [hF, hG]
    simp
  allowed_neg := by
    intro F hF
    rw [hF]
    simp

/-- The absolute boundary condition allowing every carrier. -/
def all (k : ℤ) : EichlerBoundaryCondition k where
  allowed := fun _ => True
  allowed_zero := trivial
  allowed_add := fun _ _ => trivial
  allowed_neg := fun _ => trivial

/--
Intersection of boundary conditions: a carrier is allowed only if both
conditions allow it.  This is the meet operation for the refinement order.
-/
def inf (B₁ B₂ : EichlerBoundaryCondition k) : EichlerBoundaryCondition k where
  allowed := fun F => B₁.allowed F ∧ B₂.allowed F
  allowed_zero := ⟨B₁.allowed_zero, B₂.allowed_zero⟩
  allowed_add := by
    intro F G hF hG
    exact ⟨B₁.allowed_add hF.1 hG.1, B₂.allowed_add hF.2 hG.2⟩
  allowed_neg := by
    intro F hF
    exact ⟨B₁.allowed_neg hF.1, B₂.allowed_neg hF.2⟩

/--
Sum of boundary conditions: a carrier is allowed if it splits as a sum of a
`B₁`-allowed carrier and a `B₂`-allowed carrier.  This is the join operation
for the refinement order.
-/
def sup (B₁ B₂ : EichlerBoundaryCondition k) : EichlerBoundaryCondition k where
  allowed := fun F =>
    ∃ F₁ F₂ : ℍ → ℂ, B₁.allowed F₁ ∧ B₂.allowed F₂ ∧ F = F₁ + F₂
  allowed_zero := by
    refine ⟨0, 0, B₁.allowed_zero, B₂.allowed_zero, ?_⟩
    simp
  allowed_add := by
    intro F G hF hG
    rcases hF with ⟨F₁, F₂, hF₁, hF₂, rfl⟩
    rcases hG with ⟨G₁, G₂, hG₁, hG₂, rfl⟩
    refine ⟨F₁ + G₁, F₂ + G₂, B₁.allowed_add hF₁ hG₁,
      B₂.allowed_add hF₂ hG₂, ?_⟩
    ext τ
    simp only [Pi.add_apply]
    abel
  allowed_neg := by
    intro F hF
    rcases hF with ⟨F₁, F₂, hF₁, hF₂, rfl⟩
    refine ⟨-F₁, -F₂, B₁.allowed_neg hF₁, B₂.allowed_neg hF₂, ?_⟩
    ext τ
    simp only [Pi.add_apply, Pi.neg_apply]
    abel

/--
Boundary-condition refinement: `B₁` refines `B₂` when every carrier allowed
by `B₁` is also allowed by `B₂`.  Quotienting by `B₂` is therefore coarser.
-/
def Refines (B₁ B₂ : EichlerBoundaryCondition k) : Prop :=
  ∀ carrier : ℍ → ℂ, B₁.allowed carrier → B₂.allowed carrier

theorem Refines.refl (B : EichlerBoundaryCondition k) :
    Refines B B :=
  fun _ hallowed => hallowed

theorem Refines.trans {B₁ B₂ B₃ : EichlerBoundaryCondition k}
    (h₁₂ : Refines B₁ B₂) (h₂₃ : Refines B₂ B₃) :
    Refines B₁ B₃ :=
  fun carrier hallowed => h₂₃ carrier (h₁₂ carrier hallowed)

theorem Refines.toAll (B : EichlerBoundaryCondition k) :
    Refines B (all k) :=
  fun _ _ => trivial

theorem Refines.zeroOnly (B : EichlerBoundaryCondition k) :
    Refines (zeroOnly k) B :=
  fun carrier hcarrier => by
    rw [hcarrier]
    exact B.allowed_zero

theorem inf_refines_left (B₁ B₂ : EichlerBoundaryCondition k) :
    Refines (inf B₁ B₂) B₁ :=
  fun _ hallowed => hallowed.1

theorem inf_refines_right (B₁ B₂ : EichlerBoundaryCondition k) :
    Refines (inf B₁ B₂) B₂ :=
  fun _ hallowed => hallowed.2

theorem refines_inf
    {C B₁ B₂ : EichlerBoundaryCondition k}
    (h₁ : Refines C B₁) (h₂ : Refines C B₂) :
    Refines C (inf B₁ B₂) :=
  fun carrier hallowed => ⟨h₁ carrier hallowed, h₂ carrier hallowed⟩

theorem inf_self_refines (B : EichlerBoundaryCondition k) :
    Refines (inf B B) B :=
  inf_refines_left B B

theorem refines_inf_self (B : EichlerBoundaryCondition k) :
    Refines B (inf B B) :=
  refines_inf (Refines.refl B) (Refines.refl B)

theorem inf_refines_comm (B₁ B₂ : EichlerBoundaryCondition k) :
    Refines (inf B₁ B₂) (inf B₂ B₁) :=
  fun _ hallowed => ⟨hallowed.2, hallowed.1⟩

theorem inf_zeroOnly_refines (B : EichlerBoundaryCondition k) :
    Refines (inf (zeroOnly k) B) (zeroOnly k) :=
  inf_refines_left (zeroOnly k) B

theorem zeroOnly_refines_inf (B : EichlerBoundaryCondition k) :
    Refines (zeroOnly k) (inf (zeroOnly k) B) :=
  refines_inf (Refines.refl (zeroOnly k)) (Refines.zeroOnly B)

theorem inf_all_refines (B : EichlerBoundaryCondition k) :
    Refines (inf B (all k)) B :=
  inf_refines_left B (all k)

theorem refines_inf_all (B : EichlerBoundaryCondition k) :
    Refines B (inf B (all k)) :=
  refines_inf (Refines.refl B) (Refines.toAll B)

theorem inf_assoc_refines
    (B₁ B₂ B₃ : EichlerBoundaryCondition k) :
    Refines (inf (inf B₁ B₂) B₃) (inf B₁ (inf B₂ B₃)) :=
  fun _ hallowed => ⟨hallowed.1.1, hallowed.1.2, hallowed.2⟩

theorem refines_inf_assoc
    (B₁ B₂ B₃ : EichlerBoundaryCondition k) :
    Refines (inf B₁ (inf B₂ B₃)) (inf (inf B₁ B₂) B₃) :=
  fun _ hallowed => ⟨⟨hallowed.1, hallowed.2.1⟩, hallowed.2.2⟩

theorem inf_sup_absorb_refines
    (B C : EichlerBoundaryCondition k) :
    Refines (inf B (sup B C)) B :=
  inf_refines_left B (sup B C)

theorem refines_inf_sup_absorb
    (B C : EichlerBoundaryCondition k) :
    Refines B (inf B (sup B C)) :=
  fun carrier hallowed => by
    refine ⟨hallowed, carrier, 0, hallowed, C.allowed_zero, ?_⟩
    simp

theorem refines_sup_left (B₁ B₂ : EichlerBoundaryCondition k) :
    Refines B₁ (sup B₁ B₂) :=
  fun carrier hallowed => by
    refine ⟨carrier, 0, hallowed, B₂.allowed_zero, ?_⟩
    simp

theorem refines_sup_right (B₁ B₂ : EichlerBoundaryCondition k) :
    Refines B₂ (sup B₁ B₂) :=
  fun carrier hallowed => by
    refine ⟨0, carrier, B₁.allowed_zero, hallowed, ?_⟩
    simp

theorem sup_refines
    {B₁ B₂ C : EichlerBoundaryCondition k}
    (h₁ : Refines B₁ C) (h₂ : Refines B₂ C) :
    Refines (sup B₁ B₂) C := by
  intro carrier hallowed
  rcases hallowed with ⟨F₁, F₂, hF₁, hF₂, rfl⟩
  exact C.allowed_add (h₁ F₁ hF₁) (h₂ F₂ hF₂)

theorem sup_self_refines (B : EichlerBoundaryCondition k) :
    Refines (sup B B) B :=
  sup_refines (Refines.refl B) (Refines.refl B)

theorem refines_sup_self (B : EichlerBoundaryCondition k) :
    Refines B (sup B B) :=
  refines_sup_left B B

theorem sup_refines_comm (B₁ B₂ : EichlerBoundaryCondition k) :
    Refines (sup B₁ B₂) (sup B₂ B₁) := by
  intro carrier hallowed
  rcases hallowed with ⟨F₁, F₂, hF₁, hF₂, hcarrier⟩
  refine ⟨F₂, F₁, hF₂, hF₁, ?_⟩
  rw [hcarrier]
  ext τ
  simp only [Pi.add_apply]
  abel

theorem sup_zeroOnly_refines (B : EichlerBoundaryCondition k) :
    Refines (sup (zeroOnly k) B) B :=
  sup_refines (Refines.zeroOnly B) (Refines.refl B)

theorem refines_sup_zeroOnly (B : EichlerBoundaryCondition k) :
    Refines B (sup (zeroOnly k) B) :=
  refines_sup_right (zeroOnly k) B

theorem sup_all_refines (B : EichlerBoundaryCondition k) :
    Refines (sup B (all k)) (all k) :=
  Refines.toAll (sup B (all k))

theorem refines_sup_all (B : EichlerBoundaryCondition k) :
    Refines (all k) (sup B (all k)) := by
  intro carrier _hallowed
  refine ⟨0, carrier, B.allowed_zero, trivial, ?_⟩
  simp

theorem sup_assoc_refines
    (B₁ B₂ B₃ : EichlerBoundaryCondition k) :
    Refines (sup (sup B₁ B₂) B₃) (sup B₁ (sup B₂ B₃)) := by
  intro carrier hallowed
  rcases hallowed with ⟨F₁₂, F₃, hF₁₂, hF₃, hcarrier⟩
  rcases hF₁₂ with ⟨F₁, F₂, hF₁, hF₂, hF₁₂sum⟩
  refine ⟨F₁, F₂ + F₃, hF₁, ?_, ?_⟩
  · exact ⟨F₂, F₃, hF₂, hF₃, rfl⟩
  · rw [hcarrier, hF₁₂sum]
    ext τ
    simp only [Pi.add_apply]
    abel

theorem refines_sup_assoc
    (B₁ B₂ B₃ : EichlerBoundaryCondition k) :
    Refines (sup B₁ (sup B₂ B₃)) (sup (sup B₁ B₂) B₃) := by
  intro carrier hallowed
  rcases hallowed with ⟨F₁, F₂₃, hF₁, hF₂₃, hcarrier⟩
  rcases hF₂₃ with ⟨F₂, F₃, hF₂, hF₃, hF₂₃sum⟩
  refine ⟨F₁ + F₂, F₃, ?_, hF₃, ?_⟩
  · exact ⟨F₁, F₂, hF₁, hF₂, rfl⟩
  · rw [hcarrier, hF₂₃sum]
    ext τ
    simp only [Pi.add_apply]
    abel

theorem sup_inf_absorb_refines
    (B C : EichlerBoundaryCondition k) :
    Refines (sup B (inf B C)) B := by
  intro carrier hallowed
  rcases hallowed with ⟨F₁, F₂, hF₁, hF₂, hcarrier⟩
  rw [hcarrier]
  exact B.allowed_add hF₁ hF₂.1

theorem refines_sup_inf_absorb
    (B C : EichlerBoundaryCondition k) :
    Refines B (sup B (inf B C)) :=
  refines_sup_left B (inf B C)

end EichlerBoundaryCondition

/--
Relative Eichler cohomology relation: two cocycles differ by the boundary of
an allowed carrier.
-/
def RelativeEichlerCohomologous {k : ℤ}
    (B : EichlerBoundaryCondition k) (Ψ Φ : EichlerCocycle k) : Prop :=
  ∃ carrier : ℍ → ℂ, B.allowed carrier ∧ Ψ - Φ = boundaryEichlerCocycle k carrier

theorem RelativeEichlerCohomologous.refl {k : ℤ}
    (B : EichlerBoundaryCondition k) (Ψ : EichlerCocycle k) :
    RelativeEichlerCohomologous B Ψ Ψ := by
  refine ⟨0, B.allowed_zero, ?_⟩
  ext γ τ
  simp [boundaryEichlerCocycle]

theorem RelativeEichlerCohomologous.symm {k : ℤ}
    {B : EichlerBoundaryCondition k} {Ψ Φ : EichlerCocycle k}
    (h : RelativeEichlerCohomologous B Ψ Φ) :
    RelativeEichlerCohomologous B Φ Ψ := by
  rcases h with ⟨carrier, hallowed, hcarrier⟩
  refine ⟨-carrier, B.allowed_neg hallowed, ?_⟩
  rw [boundaryEichlerCocycle_neg, ← hcarrier]
  ext γ τ
  simp only [EichlerCocycle.sub_c, EichlerCocycle.neg_c, Pi.sub_apply, Pi.neg_apply]
  rw [neg_sub]

theorem RelativeEichlerCohomologous.trans {k : ℤ}
    {B : EichlerBoundaryCondition k} {Ψ Φ Χ : EichlerCocycle k}
    (h₁ : RelativeEichlerCohomologous B Ψ Φ)
    (h₂ : RelativeEichlerCohomologous B Φ Χ) :
    RelativeEichlerCohomologous B Ψ Χ := by
  rcases h₁ with ⟨carrier₁, hallowed₁, hcarrier₁⟩
  rcases h₂ with ⟨carrier₂, hallowed₂, hcarrier₂⟩
  refine ⟨carrier₁ + carrier₂, B.allowed_add hallowed₁ hallowed₂, ?_⟩
  rw [boundaryEichlerCocycle_add, ← hcarrier₁, ← hcarrier₂]
  ext γ τ
  simp only [EichlerCocycle.sub_c, EichlerCocycle.add_c, Pi.sub_apply, Pi.add_apply]
  abel

theorem RelativeEichlerCohomologous.isEquivalence {k : ℤ}
    (B : EichlerBoundaryCondition k) :
    Equivalence (RelativeEichlerCohomologous B) where
  refl := fun Ψ => RelativeEichlerCohomologous.refl B Ψ
  symm := fun {Ψ Φ} h => RelativeEichlerCohomologous.symm (Ψ := Ψ) (Φ := Φ) h
  trans := fun {Ψ Φ Χ} h₁ h₂ =>
    RelativeEichlerCohomologous.trans (Ψ := Ψ) (Φ := Φ) (Χ := Χ) h₁ h₂

theorem RelativeEichlerCohomologous.of_eq {k : ℤ}
    {B : EichlerBoundaryCondition k} {Ψ Φ : EichlerCocycle k}
    (h : Ψ = Φ) :
    RelativeEichlerCohomologous B Ψ Φ := by
  subst h
  exact RelativeEichlerCohomologous.refl B Ψ

theorem RelativeEichlerCohomologous.zero_right_iff_allowed_boundary {k : ℤ}
    (B : EichlerBoundaryCondition k) (Ψ : EichlerCocycle k) :
    RelativeEichlerCohomologous B Ψ 0 ↔
      ∃ carrier : ℍ → ℂ, B.allowed carrier ∧ Ψ = boundaryEichlerCocycle k carrier := by
  constructor
  · rintro ⟨carrier, hallowed, hcarrier⟩
    refine ⟨carrier, hallowed, ?_⟩
    rw [← hcarrier]
    ext γ τ
    simp
  · rintro ⟨carrier, hallowed, hcarrier⟩
    refine ⟨carrier, hallowed, ?_⟩
    rw [← hcarrier]
    ext γ τ
    simp

theorem relative_all_iff_cohomologous {k : ℤ} (Ψ Φ : EichlerCocycle k) :
    RelativeEichlerCohomologous (EichlerBoundaryCondition.all k) Ψ Φ ↔
      EichlerCohomologous Ψ Φ := by
  constructor
  · rintro ⟨carrier, _hallowed, hcarrier⟩
    exact ⟨carrier, hcarrier⟩
  · rintro ⟨carrier, hcarrier⟩
    exact ⟨carrier, trivial, hcarrier⟩

theorem relative_zeroOnly_iff_eq {k : ℤ} (Ψ Φ : EichlerCocycle k) :
    RelativeEichlerCohomologous (EichlerBoundaryCondition.zeroOnly k) Ψ Φ ↔
      Ψ = Φ := by
  constructor
  · rintro ⟨carrier, hallowed, hcarrier⟩
    rw [hallowed, boundaryEichlerCocycle_zero] at hcarrier
    exact sub_eq_zero.mp hcarrier
  · intro h
    subst h
    exact RelativeEichlerCohomologous.refl (EichlerBoundaryCondition.zeroOnly k) Ψ

theorem relative_sup_iff_exists_intermediate {k : ℤ}
    (B₁ B₂ : EichlerBoundaryCondition k) (Ψ Φ : EichlerCocycle k) :
    RelativeEichlerCohomologous (EichlerBoundaryCondition.sup B₁ B₂) Ψ Φ ↔
      ∃ Χ : EichlerCocycle k,
        RelativeEichlerCohomologous B₁ Ψ Χ ∧
          RelativeEichlerCohomologous B₂ Χ Φ := by
  constructor
  · rintro ⟨carrier, hallowed, hcarrier⟩
    rcases hallowed with ⟨F₁, F₂, hF₁, hF₂, hcarrier_sum⟩
    let Χ : EichlerCocycle k := Φ + boundaryEichlerCocycle k F₂
    refine ⟨Χ, ?_, ?_⟩
    · refine ⟨F₁, hF₁, ?_⟩
      rw [hcarrier_sum, boundaryEichlerCocycle_add] at hcarrier
      ext γ τ
      have hpoint :
          Ψ.c γ τ - Φ.c γ τ =
            (boundaryEichlerCocycle k F₁).c γ τ +
              (boundaryEichlerCocycle k F₂).c γ τ := by
        have hraw :=
          congrFun (congrArg (fun C : EichlerCocycle k => C.c γ) hcarrier) τ
        simpa only [EichlerCocycle.sub_c, EichlerCocycle.add_c, Pi.sub_apply,
          Pi.add_apply] using hraw
      change
        Ψ.c γ τ - (Φ.c γ τ + (boundaryEichlerCocycle k F₂).c γ τ) =
          (boundaryEichlerCocycle k F₁).c γ τ
      calc
        Ψ.c γ τ - (Φ.c γ τ + (boundaryEichlerCocycle k F₂).c γ τ)
            = (Ψ.c γ τ - Φ.c γ τ) -
                (boundaryEichlerCocycle k F₂).c γ τ := by ring
        _ = ((boundaryEichlerCocycle k F₁).c γ τ +
                (boundaryEichlerCocycle k F₂).c γ τ) -
              (boundaryEichlerCocycle k F₂).c γ τ := by rw [hpoint]
        _ = (boundaryEichlerCocycle k F₁).c γ τ := by ring
    · refine ⟨F₂, hF₂, ?_⟩
      ext γ τ
      simp only [Χ, EichlerCocycle.sub_c, EichlerCocycle.add_c, Pi.sub_apply,
        Pi.add_apply]
      abel
  · rintro ⟨Χ, hΨΧ, hΧΦ⟩
    rcases hΨΧ with ⟨F₁, hF₁, hcarrier₁⟩
    rcases hΧΦ with ⟨F₂, hF₂, hcarrier₂⟩
    refine ⟨F₁ + F₂, ⟨F₁, F₂, hF₁, hF₂, rfl⟩, ?_⟩
    rw [boundaryEichlerCocycle_add, ← hcarrier₁, ← hcarrier₂]
    ext γ τ
    simp only [EichlerCocycle.sub_c, EichlerCocycle.add_c, Pi.sub_apply,
      Pi.add_apply]
    abel

/-- The setoid attached to a relative boundary condition. -/
def RelativeEichlerCohomologousSetoid {k : ℤ}
    (B : EichlerBoundaryCondition k) : Setoid (EichlerCocycle k) where
  r := RelativeEichlerCohomologous B
  iseqv := RelativeEichlerCohomologous.isEquivalence B

/-- Eichler cohomology classes modulo only the boundaries allowed by `B`. -/
abbrev RelativeEichlerCohomologyClass {k : ℤ}
    (B : EichlerBoundaryCondition k) : Type :=
  Quotient (RelativeEichlerCohomologousSetoid B)

namespace RelativeEichlerCohomologyClass

variable {k : ℤ} {B : EichlerBoundaryCondition k}

/-- The relative cohomology class represented by an Eichler cocycle. -/
def of (Ψ : EichlerCocycle k) : RelativeEichlerCohomologyClass B :=
  Quotient.mk (RelativeEichlerCohomologousSetoid B) Ψ

theorem of_eq_of_relative {Ψ Φ : EichlerCocycle k}
    (h : RelativeEichlerCohomologous B Ψ Φ) :
    of (B := B) Ψ = of (B := B) Φ :=
  Quotient.sound h

theorem relative_of_of_eq {Ψ Φ : EichlerCocycle k}
    (h : of (B := B) Ψ = of (B := B) Φ) :
    RelativeEichlerCohomologous B Ψ Φ :=
  Quotient.exact h

theorem of_eq_iff_relative {Ψ Φ : EichlerCocycle k} :
    of (B := B) Ψ = of (B := B) Φ ↔ RelativeEichlerCohomologous B Ψ Φ :=
  ⟨relative_of_of_eq, of_eq_of_relative⟩

instance : Zero (RelativeEichlerCohomologyClass B) where
  zero := of 0

instance : Add (RelativeEichlerCohomologyClass B) where
  add := Quotient.map₂ (fun Ψ Φ : EichlerCocycle k => Ψ + Φ)
    (fun _ _ hΨ _ _ hΦ =>
      let ⟨carrier₁, hallowed₁, hcarrier₁⟩ := hΨ
      let ⟨carrier₂, hallowed₂, hcarrier₂⟩ := hΦ
      ⟨carrier₁ + carrier₂, B.allowed_add hallowed₁ hallowed₂, by
        rw [boundaryEichlerCocycle_add, ← hcarrier₁, ← hcarrier₂]
        ext γ τ
        simp only [EichlerCocycle.sub_c, EichlerCocycle.add_c, Pi.sub_apply, Pi.add_apply]
        abel⟩)

instance : Neg (RelativeEichlerCohomologyClass B) where
  neg := Quotient.map (fun Ψ : EichlerCocycle k => -Ψ)
    (fun _ _ h =>
      let ⟨carrier, hallowed, hcarrier⟩ := h
      ⟨-carrier, B.allowed_neg hallowed, by
        rw [boundaryEichlerCocycle_neg, ← hcarrier]
        ext γ τ
        simp only [EichlerCocycle.sub_c, EichlerCocycle.neg_c, Pi.sub_apply, Pi.neg_apply]
        abel⟩)

instance : Sub (RelativeEichlerCohomologyClass B) where
  sub := Quotient.map₂ (fun Ψ Φ : EichlerCocycle k => Ψ - Φ)
    (fun _ _ hΨ _ _ hΦ =>
      let ⟨carrier₁, hallowed₁, hcarrier₁⟩ := hΨ
      let ⟨carrier₂, hallowed₂, hcarrier₂⟩ := hΦ
      ⟨carrier₁ - carrier₂, B.allowed_sub hallowed₁ hallowed₂, by
        rw [boundaryEichlerCocycle_sub, ← hcarrier₁, ← hcarrier₂]
        ext γ τ
        simp only [EichlerCocycle.sub_c, Pi.sub_apply]
        abel⟩)

@[simp]
theorem of_zero : of (0 : EichlerCocycle k) = (0 : RelativeEichlerCohomologyClass B) :=
  rfl

@[simp]
theorem of_add (Ψ Φ : EichlerCocycle k) :
    of (B := B) (Ψ + Φ) = of (B := B) Ψ + of (B := B) Φ :=
  rfl

@[simp]
theorem of_neg (Ψ : EichlerCocycle k) :
    of (B := B) (-Ψ) = -of (B := B) Ψ :=
  rfl

@[simp]
theorem of_sub (Ψ Φ : EichlerCocycle k) :
    of (B := B) (Ψ - Φ) = of (B := B) Ψ - of (B := B) Φ :=
  rfl

theorem eq_zero_iff_allowed_boundary (Ψ : EichlerCocycle k) :
    of Ψ = (0 : RelativeEichlerCohomologyClass B) ↔
      ∃ carrier : ℍ → ℂ, B.allowed carrier ∧ Ψ = boundaryEichlerCocycle k carrier := by
  rw [← of_zero]
  exact of_eq_iff_relative.trans
    (RelativeEichlerCohomologous.zero_right_iff_allowed_boundary B Ψ)

theorem zero_add (x : RelativeEichlerCohomologyClass B) :
    0 + x = x := by
  refine Quotient.inductionOn x ?_
  intro Ψ
  change of (B := B) (0 + Ψ) = of (B := B) Ψ
  apply of_eq_of_relative
  apply RelativeEichlerCohomologous.of_eq
  ext γ τ
  simp

theorem add_zero (x : RelativeEichlerCohomologyClass B) :
    x + 0 = x := by
  refine Quotient.inductionOn x ?_
  intro Ψ
  change of (B := B) (Ψ + 0) = of (B := B) Ψ
  apply of_eq_of_relative
  apply RelativeEichlerCohomologous.of_eq
  ext γ τ
  simp

theorem add_comm (x y : RelativeEichlerCohomologyClass B) :
    x + y = y + x := by
  refine Quotient.inductionOn₂ x y ?_
  intro Ψ Φ
  change of (B := B) (Ψ + Φ) = of (B := B) (Φ + Ψ)
  apply of_eq_of_relative
  apply RelativeEichlerCohomologous.of_eq
  ext γ τ
  simp
  abel

theorem add_assoc (x y z : RelativeEichlerCohomologyClass B) :
    x + y + z = x + (y + z) := by
  refine Quotient.inductionOn x ?_
  intro Ψ
  refine Quotient.inductionOn y ?_
  intro Φ
  refine Quotient.inductionOn z ?_
  intro Α
  change of (B := B) ((Ψ + Φ) + Α) = of (B := B) (Ψ + (Φ + Α))
  apply of_eq_of_relative
  apply RelativeEichlerCohomologous.of_eq
  ext γ τ
  simp
  abel

theorem add_left_neg (x : RelativeEichlerCohomologyClass B) :
    -x + x = 0 := by
  refine Quotient.inductionOn x ?_
  intro Ψ
  change of (B := B) (-Ψ + Ψ) = 0
  rw [← of_zero]
  apply of_eq_of_relative
  apply RelativeEichlerCohomologous.of_eq
  ext γ τ
  simp

theorem sub_eq_add_neg (x y : RelativeEichlerCohomologyClass B) :
    x - y = x + -y := by
  refine Quotient.inductionOn₂ x y ?_
  intro Ψ Φ
  rfl

instance : AddCommGroup (RelativeEichlerCohomologyClass B) where
  add_assoc := RelativeEichlerCohomologyClass.add_assoc
  zero_add := RelativeEichlerCohomologyClass.zero_add
  add_zero := RelativeEichlerCohomologyClass.add_zero
  neg_add_cancel := RelativeEichlerCohomologyClass.add_left_neg
  add_comm := RelativeEichlerCohomologyClass.add_comm
  sub_eq_add_neg := RelativeEichlerCohomologyClass.sub_eq_add_neg
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- Read a cocycle as a class in the finest relative quotient. -/
noncomputable def ofZeroOnly (k : ℤ) :
    EichlerCocycle k →+ RelativeEichlerCohomologyClass
      (EichlerBoundaryCondition.zeroOnly k) where
  toFun := fun Ψ => of (B := EichlerBoundaryCondition.zeroOnly k) Ψ
  map_zero' := rfl
  map_add' := by
    intro Ψ Φ
    rfl

@[simp]
theorem ofZeroOnly_apply (k : ℤ) (Ψ : EichlerCocycle k) :
    ofZeroOnly k Ψ = of (B := EichlerBoundaryCondition.zeroOnly k) Ψ :=
  rfl

/-- The finest relative quotient maps back to its unique cocycle representative. -/
noncomputable def toCocycleZeroOnly (k : ℤ) :
    RelativeEichlerCohomologyClass (EichlerBoundaryCondition.zeroOnly k) →+
      EichlerCocycle k where
  toFun := Quotient.lift
    (fun Ψ : EichlerCocycle k => Ψ)
    (fun Ψ Φ hrel => (relative_zeroOnly_iff_eq Ψ Φ).mp hrel)
  map_zero' := rfl
  map_add' := by
    intro x y
    refine Quotient.inductionOn₂ x y ?_
    intro Ψ Φ
    rfl

@[simp]
theorem toCocycleZeroOnly_of (k : ℤ) (Ψ : EichlerCocycle k) :
    toCocycleZeroOnly k (of (B := EichlerBoundaryCondition.zeroOnly k) Ψ) = Ψ :=
  rfl

theorem ofZeroOnly_toCocycleZeroOnly
    (k : ℤ)
    (x : RelativeEichlerCohomologyClass (EichlerBoundaryCondition.zeroOnly k)) :
    ofZeroOnly k (toCocycleZeroOnly k x) = x := by
  refine Quotient.inductionOn x ?_
  intro Ψ
  rfl

theorem toCocycleZeroOnly_ofZeroOnly (k : ℤ) (Ψ : EichlerCocycle k) :
    toCocycleZeroOnly k (ofZeroOnly k Ψ) = Ψ :=
  rfl

/--
The finest relative quotient is additively equivalent to the raw group of
Eichler cocycles.  It is the bottom object in the relative quotient ladder.
-/
noncomputable def zeroOnlyAddEquivCocycle (k : ℤ) :
    RelativeEichlerCohomologyClass (EichlerBoundaryCondition.zeroOnly k) ≃+
      EichlerCocycle k where
  toFun := toCocycleZeroOnly k
  invFun := ofZeroOnly k
  left_inv := ofZeroOnly_toCocycleZeroOnly k
  right_inv := toCocycleZeroOnly_ofZeroOnly k
  map_add' := by
    intro x y
    exact (toCocycleZeroOnly k).map_add x y

@[simp]
theorem zeroOnlyAddEquivCocycle_apply
    (k : ℤ)
    (x : RelativeEichlerCohomologyClass (EichlerBoundaryCondition.zeroOnly k)) :
    zeroOnlyAddEquivCocycle k x = toCocycleZeroOnly k x :=
  rfl

@[simp]
theorem zeroOnlyAddEquivCocycle_symm_apply
    (k : ℤ) (Ψ : EichlerCocycle k) :
    (zeroOnlyAddEquivCocycle k).symm Ψ = ofZeroOnly k Ψ :=
  rfl

/--
Forget the boundary restriction: every relative class maps to its absolute
Eichler cohomology class.
-/
noncomputable def toAbsolute (B : EichlerBoundaryCondition k) :
    RelativeEichlerCohomologyClass B →+ EichlerCohomologyClass k where
  toFun := Quotient.lift EichlerCohomologyClass.of (fun Ψ Φ h => by
    rcases h with ⟨carrier, _hallowed, hcarrier⟩
    exact EichlerCohomologyClass.of_eq_of_cohomologous ⟨carrier, hcarrier⟩)
  map_zero' := rfl
  map_add' := by
    intro x y
    refine Quotient.inductionOn₂ x y ?_
    intro Ψ Φ
    rfl

@[simp]
theorem toAbsolute_of (B : EichlerBoundaryCondition k) (Ψ : EichlerCocycle k) :
    toAbsolute B (of (B := B) Ψ) = EichlerCohomologyClass.of Ψ :=
  rfl

theorem toAbsolute_eq_zero_of_allowed_boundary
    (B : EichlerBoundaryCondition k) {Ψ : EichlerCocycle k}
    (hΨ : ∃ carrier : ℍ → ℂ, B.allowed carrier ∧ Ψ = boundaryEichlerCocycle k carrier) :
    toAbsolute B (of (B := B) Ψ) = 0 := by
  rcases hΨ with ⟨carrier, _hallowed, hcarrier⟩
  rw [toAbsolute_of, EichlerCohomologyClass.eq_zero_iff_boundary]
  exact ⟨carrier, hcarrier⟩

/--
If `B₁` refines `B₂`, then the relative quotient for `B₁` maps additively to
the coarser relative quotient for `B₂`.
-/
noncomputable def mapOfRefines
    {B₁ B₂ : EichlerBoundaryCondition k}
    (h : EichlerBoundaryCondition.Refines B₁ B₂) :
    RelativeEichlerCohomologyClass B₁ →+ RelativeEichlerCohomologyClass B₂ where
  toFun := Quotient.lift
    (fun Ψ : EichlerCocycle k => of (B := B₂) Ψ)
    (fun Ψ Φ hrel => by
      rcases hrel with ⟨carrier, hallowed, hcarrier⟩
      exact of_eq_of_relative ⟨carrier, h carrier hallowed, hcarrier⟩)
  map_zero' := rfl
  map_add' := by
    intro x y
    refine Quotient.inductionOn₂ x y ?_
    intro Ψ Φ
    rfl

@[simp]
theorem mapOfRefines_of
    {B₁ B₂ : EichlerBoundaryCondition k}
    (h : EichlerBoundaryCondition.Refines B₁ B₂) (Ψ : EichlerCocycle k) :
    mapOfRefines h (of (B := B₁) Ψ) = of (B := B₂) Ψ :=
  rfl

theorem mapOfRefines_congr
    {B₁ B₂ : EichlerBoundaryCondition k}
    (h h' : EichlerBoundaryCondition.Refines B₁ B₂)
    (x : RelativeEichlerCohomologyClass B₁) :
    mapOfRefines h x = mapOfRefines h' x := by
  refine Quotient.inductionOn x ?_
  intro Ψ
  rfl

theorem mapOfRefines_of_eq_iff
    {B₁ B₂ : EichlerBoundaryCondition k}
    (h : EichlerBoundaryCondition.Refines B₁ B₂) (Ψ Φ : EichlerCocycle k) :
    mapOfRefines h (of (B := B₁) Ψ) =
        mapOfRefines h (of (B := B₁) Φ) ↔
      RelativeEichlerCohomologous B₂ Ψ Φ := by
  change of (B := B₂) Ψ = of (B := B₂) Φ ↔
    RelativeEichlerCohomologous B₂ Ψ Φ
  exact of_eq_iff_relative

theorem mapOfRefines_zeroOnly_eq_iff
    (B : EichlerBoundaryCondition k) (Ψ Φ : EichlerCocycle k) :
    mapOfRefines (EichlerBoundaryCondition.Refines.zeroOnly B)
        (ofZeroOnly k Ψ) =
      mapOfRefines (EichlerBoundaryCondition.Refines.zeroOnly B)
        (ofZeroOnly k Φ) ↔
      RelativeEichlerCohomologous B Ψ Φ :=
  mapOfRefines_of_eq_iff (EichlerBoundaryCondition.Refines.zeroOnly B) Ψ Φ

theorem mapOfRefines_of_eq_zero_iff
    {B₁ B₂ : EichlerBoundaryCondition k}
    (h : EichlerBoundaryCondition.Refines B₁ B₂) (Ψ : EichlerCocycle k) :
    mapOfRefines h (of (B := B₁) Ψ) = 0 ↔
      ∃ carrier : ℍ → ℂ,
        B₂.allowed carrier ∧ Ψ = boundaryEichlerCocycle k carrier := by
  change of (B := B₂) Ψ = 0 ↔
    ∃ carrier : ℍ → ℂ,
      B₂.allowed carrier ∧ Ψ = boundaryEichlerCocycle k carrier
  exact eq_zero_iff_allowed_boundary Ψ

theorem mapOfRefines_zeroOnly_eq_zero_iff
    (B : EichlerBoundaryCondition k) (Ψ : EichlerCocycle k) :
    mapOfRefines (EichlerBoundaryCondition.Refines.zeroOnly B)
        (ofZeroOnly k Ψ) = 0 ↔
      ∃ carrier : ℍ → ℂ,
        B.allowed carrier ∧ Ψ = boundaryEichlerCocycle k carrier :=
  mapOfRefines_of_eq_zero_iff (EichlerBoundaryCondition.Refines.zeroOnly B) Ψ

theorem toAbsolute_of_eq_zero_iff_boundary
    (B : EichlerBoundaryCondition k) (Ψ : EichlerCocycle k) :
    toAbsolute B (of (B := B) Ψ) = 0 ↔
      ∃ carrier : ℍ → ℂ, Ψ = boundaryEichlerCocycle k carrier := by
  rw [toAbsolute_of, EichlerCohomologyClass.eq_zero_iff_boundary]

theorem toAbsolute_of_eq_iff_cohomologous
    (B : EichlerBoundaryCondition k) (Ψ Φ : EichlerCocycle k) :
    toAbsolute B (of (B := B) Ψ) =
        toAbsolute B (of (B := B) Φ) ↔
      EichlerCohomologous Ψ Φ := by
  rw [toAbsolute_of, toAbsolute_of, EichlerCohomologyClass.of_eq_iff_cohomologous]

theorem mapOfRefines_refl
    (B : EichlerBoundaryCondition k)
    (x : RelativeEichlerCohomologyClass B) :
    mapOfRefines (EichlerBoundaryCondition.Refines.refl B) x = x := by
  refine Quotient.inductionOn x ?_
  intro Ψ
  rfl

theorem mapOfRefines_trans
    {B₁ B₂ B₃ : EichlerBoundaryCondition k}
    (h₁₂ : EichlerBoundaryCondition.Refines B₁ B₂)
    (h₂₃ : EichlerBoundaryCondition.Refines B₂ B₃)
    (x : RelativeEichlerCohomologyClass B₁) :
    mapOfRefines h₂₃ (mapOfRefines h₁₂ x) =
      mapOfRefines (EichlerBoundaryCondition.Refines.trans h₁₂ h₂₃) x := by
  refine Quotient.inductionOn x ?_
  intro Ψ
  rfl

/--
Mutual refinement of boundary conditions induces an additive equivalence of
the corresponding relative quotients.
-/
noncomputable def addEquivOfRefines
    {B₁ B₂ : EichlerBoundaryCondition k}
    (h₁₂ : EichlerBoundaryCondition.Refines B₁ B₂)
    (h₂₁ : EichlerBoundaryCondition.Refines B₂ B₁) :
    RelativeEichlerCohomologyClass B₁ ≃+ RelativeEichlerCohomologyClass B₂ where
  toFun := mapOfRefines h₁₂
  invFun := mapOfRefines h₂₁
  left_inv := by
    intro x
    calc
      mapOfRefines h₂₁ (mapOfRefines h₁₂ x)
          = mapOfRefines (EichlerBoundaryCondition.Refines.trans h₁₂ h₂₁) x := by
              exact mapOfRefines_trans h₁₂ h₂₁ x
      _ = mapOfRefines (EichlerBoundaryCondition.Refines.refl _) x := by
              exact mapOfRefines_congr
                (EichlerBoundaryCondition.Refines.trans h₁₂ h₂₁)
                (EichlerBoundaryCondition.Refines.refl _) x
      _ = x := mapOfRefines_refl _ x
  right_inv := by
    intro x
    calc
      mapOfRefines h₁₂ (mapOfRefines h₂₁ x)
          = mapOfRefines (EichlerBoundaryCondition.Refines.trans h₂₁ h₁₂) x := by
              exact mapOfRefines_trans h₂₁ h₁₂ x
      _ = mapOfRefines (EichlerBoundaryCondition.Refines.refl _) x := by
              exact mapOfRefines_congr
                (EichlerBoundaryCondition.Refines.trans h₂₁ h₁₂)
                (EichlerBoundaryCondition.Refines.refl _) x
      _ = x := mapOfRefines_refl _ x
  map_add' := by
    intro x y
    exact (mapOfRefines h₁₂).map_add x y

@[simp]
theorem addEquivOfRefines_apply
    {B₁ B₂ : EichlerBoundaryCondition k}
    (h₁₂ : EichlerBoundaryCondition.Refines B₁ B₂)
    (h₂₁ : EichlerBoundaryCondition.Refines B₂ B₁)
    (x : RelativeEichlerCohomologyClass B₁) :
    addEquivOfRefines h₁₂ h₂₁ x = mapOfRefines h₁₂ x :=
  rfl

@[simp]
theorem addEquivOfRefines_symm_apply
    {B₁ B₂ : EichlerBoundaryCondition k}
    (h₁₂ : EichlerBoundaryCondition.Refines B₁ B₂)
    (h₂₁ : EichlerBoundaryCondition.Refines B₂ B₁)
    (x : RelativeEichlerCohomologyClass B₂) :
    (addEquivOfRefines h₁₂ h₂₁).symm x = mapOfRefines h₂₁ x :=
  rfl

/-- Commutativity of meet as an additive equivalence of relative quotients. -/
noncomputable def infCommAddEquiv (B₁ B₂ : EichlerBoundaryCondition k) :
    RelativeEichlerCohomologyClass (EichlerBoundaryCondition.inf B₁ B₂) ≃+
      RelativeEichlerCohomologyClass (EichlerBoundaryCondition.inf B₂ B₁) :=
  addEquivOfRefines
    (EichlerBoundaryCondition.inf_refines_comm B₁ B₂)
    (EichlerBoundaryCondition.inf_refines_comm B₂ B₁)

/-- Commutativity of join as an additive equivalence of relative quotients. -/
noncomputable def supCommAddEquiv (B₁ B₂ : EichlerBoundaryCondition k) :
    RelativeEichlerCohomologyClass (EichlerBoundaryCondition.sup B₁ B₂) ≃+
      RelativeEichlerCohomologyClass (EichlerBoundaryCondition.sup B₂ B₁) :=
  addEquivOfRefines
    (EichlerBoundaryCondition.sup_refines_comm B₁ B₂)
    (EichlerBoundaryCondition.sup_refines_comm B₂ B₁)

/-- Idempotence of meet as an additive equivalence of relative quotients. -/
noncomputable def infIdemAddEquiv (B : EichlerBoundaryCondition k) :
    RelativeEichlerCohomologyClass (EichlerBoundaryCondition.inf B B) ≃+
      RelativeEichlerCohomologyClass B :=
  addEquivOfRefines
    (EichlerBoundaryCondition.inf_self_refines B)
    (EichlerBoundaryCondition.refines_inf_self B)

/-- Idempotence of join as an additive equivalence of relative quotients. -/
noncomputable def supIdemAddEquiv (B : EichlerBoundaryCondition k) :
    RelativeEichlerCohomologyClass (EichlerBoundaryCondition.sup B B) ≃+
      RelativeEichlerCohomologyClass B :=
  addEquivOfRefines
    (EichlerBoundaryCondition.sup_self_refines B)
    (EichlerBoundaryCondition.refines_sup_self B)

/-- `zeroOnly` is the identity for meet, up to quotient equivalence. -/
noncomputable def infZeroOnlyAddEquiv (B : EichlerBoundaryCondition k) :
    RelativeEichlerCohomologyClass
        (EichlerBoundaryCondition.inf (EichlerBoundaryCondition.zeroOnly k) B) ≃+
      RelativeEichlerCohomologyClass (EichlerBoundaryCondition.zeroOnly k) :=
  addEquivOfRefines
    (EichlerBoundaryCondition.inf_zeroOnly_refines B)
    (EichlerBoundaryCondition.zeroOnly_refines_inf B)

/-- `all` is the identity for meet, up to quotient equivalence. -/
noncomputable def infAllAddEquiv (B : EichlerBoundaryCondition k) :
    RelativeEichlerCohomologyClass
        (EichlerBoundaryCondition.inf B (EichlerBoundaryCondition.all k)) ≃+
      RelativeEichlerCohomologyClass B :=
  addEquivOfRefines
    (EichlerBoundaryCondition.inf_all_refines B)
    (EichlerBoundaryCondition.refines_inf_all B)

/-- `zeroOnly` is the identity for join, up to quotient equivalence. -/
noncomputable def supZeroOnlyAddEquiv (B : EichlerBoundaryCondition k) :
    RelativeEichlerCohomologyClass
        (EichlerBoundaryCondition.sup (EichlerBoundaryCondition.zeroOnly k) B) ≃+
      RelativeEichlerCohomologyClass B :=
  addEquivOfRefines
    (EichlerBoundaryCondition.sup_zeroOnly_refines B)
    (EichlerBoundaryCondition.refines_sup_zeroOnly B)

/-- `all` is absorbing for join, up to quotient equivalence. -/
noncomputable def supAllAddEquiv (B : EichlerBoundaryCondition k) :
    RelativeEichlerCohomologyClass
        (EichlerBoundaryCondition.sup B (EichlerBoundaryCondition.all k)) ≃+
      RelativeEichlerCohomologyClass (EichlerBoundaryCondition.all k) :=
  addEquivOfRefines
    (EichlerBoundaryCondition.sup_all_refines B)
    (EichlerBoundaryCondition.refines_sup_all B)

/-- Associativity of meet as an additive equivalence of relative quotients. -/
noncomputable def infAssocAddEquiv
    (B₁ B₂ B₃ : EichlerBoundaryCondition k) :
    RelativeEichlerCohomologyClass
        (EichlerBoundaryCondition.inf (EichlerBoundaryCondition.inf B₁ B₂) B₃) ≃+
      RelativeEichlerCohomologyClass
        (EichlerBoundaryCondition.inf B₁ (EichlerBoundaryCondition.inf B₂ B₃)) :=
  addEquivOfRefines
    (EichlerBoundaryCondition.inf_assoc_refines B₁ B₂ B₃)
    (EichlerBoundaryCondition.refines_inf_assoc B₁ B₂ B₃)

/-- Associativity of join as an additive equivalence of relative quotients. -/
noncomputable def supAssocAddEquiv
    (B₁ B₂ B₃ : EichlerBoundaryCondition k) :
    RelativeEichlerCohomologyClass
        (EichlerBoundaryCondition.sup (EichlerBoundaryCondition.sup B₁ B₂) B₃) ≃+
      RelativeEichlerCohomologyClass
        (EichlerBoundaryCondition.sup B₁ (EichlerBoundaryCondition.sup B₂ B₃)) :=
  addEquivOfRefines
    (EichlerBoundaryCondition.sup_assoc_refines B₁ B₂ B₃)
    (EichlerBoundaryCondition.refines_sup_assoc B₁ B₂ B₃)

/-- Absorption `B ∧ (B ∨ C) = B` as an additive equivalence of quotients. -/
noncomputable def infSupAbsorbAddEquiv
    (B C : EichlerBoundaryCondition k) :
    RelativeEichlerCohomologyClass
        (EichlerBoundaryCondition.inf B (EichlerBoundaryCondition.sup B C)) ≃+
      RelativeEichlerCohomologyClass B :=
  addEquivOfRefines
    (EichlerBoundaryCondition.inf_sup_absorb_refines B C)
    (EichlerBoundaryCondition.refines_inf_sup_absorb B C)

/-- Absorption `B ∨ (B ∧ C) = B` as an additive equivalence of quotients. -/
noncomputable def supInfAbsorbAddEquiv
    (B C : EichlerBoundaryCondition k) :
    RelativeEichlerCohomologyClass
        (EichlerBoundaryCondition.sup B (EichlerBoundaryCondition.inf B C)) ≃+
      RelativeEichlerCohomologyClass B :=
  addEquivOfRefines
    (EichlerBoundaryCondition.sup_inf_absorb_refines B C)
    (EichlerBoundaryCondition.refines_sup_inf_absorb B C)

theorem mapOfRefines_zeroOnly
    (B : EichlerBoundaryCondition k)
    (x : RelativeEichlerCohomologyClass (EichlerBoundaryCondition.zeroOnly k)) :
    mapOfRefines (EichlerBoundaryCondition.Refines.zeroOnly B) x =
      of (B := B) (toCocycleZeroOnly k x) := by
  refine Quotient.inductionOn x ?_
  intro Ψ
  rfl

/--
The quotient for the intersection of two boundary conditions maps to the
product of the two individual relative quotients.
-/
noncomputable def infToProduct (B₁ B₂ : EichlerBoundaryCondition k) :
    RelativeEichlerCohomologyClass (EichlerBoundaryCondition.inf B₁ B₂) →+
      RelativeEichlerCohomologyClass B₁ × RelativeEichlerCohomologyClass B₂ where
  toFun := fun x =>
    (mapOfRefines (EichlerBoundaryCondition.inf_refines_left B₁ B₂) x,
      mapOfRefines (EichlerBoundaryCondition.inf_refines_right B₁ B₂) x)
  map_zero' := by
    ext <;> rfl
  map_add' := by
    intro x y
    ext <;> simp

@[simp]
theorem infToProduct_fst
    (B₁ B₂ : EichlerBoundaryCondition k)
    (x : RelativeEichlerCohomologyClass (EichlerBoundaryCondition.inf B₁ B₂)) :
    (infToProduct B₁ B₂ x).1 =
      mapOfRefines (EichlerBoundaryCondition.inf_refines_left B₁ B₂) x :=
  rfl

@[simp]
theorem infToProduct_snd
    (B₁ B₂ : EichlerBoundaryCondition k)
    (x : RelativeEichlerCohomologyClass (EichlerBoundaryCondition.inf B₁ B₂)) :
    (infToProduct B₁ B₂ x).2 =
      mapOfRefines (EichlerBoundaryCondition.inf_refines_right B₁ B₂) x :=
  rfl

@[simp]
theorem infToProduct_of
    (B₁ B₂ : EichlerBoundaryCondition k) (Ψ : EichlerCocycle k) :
    infToProduct B₁ B₂
        (of (B := EichlerBoundaryCondition.inf B₁ B₂) Ψ) =
      (of (B := B₁) Ψ, of (B := B₂) Ψ) :=
  rfl

theorem infToProduct_eq_iff
    (B₁ B₂ : EichlerBoundaryCondition k)
    (x y : RelativeEichlerCohomologyClass (EichlerBoundaryCondition.inf B₁ B₂)) :
    infToProduct B₁ B₂ x = infToProduct B₁ B₂ y ↔
      mapOfRefines (EichlerBoundaryCondition.inf_refines_left B₁ B₂) x =
          mapOfRefines (EichlerBoundaryCondition.inf_refines_left B₁ B₂) y ∧
        mapOfRefines (EichlerBoundaryCondition.inf_refines_right B₁ B₂) x =
          mapOfRefines (EichlerBoundaryCondition.inf_refines_right B₁ B₂) y := by
  constructor
  · intro h
    constructor
    · exact congrArg Prod.fst h
    · exact congrArg Prod.snd h
  · rintro ⟨hleft, hright⟩
    change
      (mapOfRefines (EichlerBoundaryCondition.inf_refines_left B₁ B₂) x,
        mapOfRefines (EichlerBoundaryCondition.inf_refines_right B₁ B₂) x) =
        (mapOfRefines (EichlerBoundaryCondition.inf_refines_left B₁ B₂) y,
          mapOfRefines (EichlerBoundaryCondition.inf_refines_right B₁ B₂) y)
    exact Prod.ext hleft hright

theorem infToProduct_of_eq_iff
    (B₁ B₂ : EichlerBoundaryCondition k) (Ψ Φ : EichlerCocycle k) :
    infToProduct B₁ B₂
        (of (B := EichlerBoundaryCondition.inf B₁ B₂) Ψ) =
      infToProduct B₁ B₂
        (of (B := EichlerBoundaryCondition.inf B₁ B₂) Φ) ↔
      RelativeEichlerCohomologous B₁ Ψ Φ ∧
        RelativeEichlerCohomologous B₂ Ψ Φ := by
  rw [infToProduct_eq_iff]
  constructor
  · rintro ⟨hleft, hright⟩
    constructor
    · exact (mapOfRefines_of_eq_iff
        (EichlerBoundaryCondition.inf_refines_left B₁ B₂) Ψ Φ).mp hleft
    · exact (mapOfRefines_of_eq_iff
        (EichlerBoundaryCondition.inf_refines_right B₁ B₂) Ψ Φ).mp hright
  · rintro ⟨hleft, hright⟩
    constructor
    · exact (mapOfRefines_of_eq_iff
        (EichlerBoundaryCondition.inf_refines_left B₁ B₂) Ψ Φ).mpr hleft
    · exact (mapOfRefines_of_eq_iff
        (EichlerBoundaryCondition.inf_refines_right B₁ B₂) Ψ Φ).mpr hright

theorem infToProduct_eq_zero_iff
    (B₁ B₂ : EichlerBoundaryCondition k)
    (x : RelativeEichlerCohomologyClass (EichlerBoundaryCondition.inf B₁ B₂)) :
    infToProduct B₁ B₂ x = 0 ↔
      mapOfRefines (EichlerBoundaryCondition.inf_refines_left B₁ B₂) x = 0 ∧
        mapOfRefines (EichlerBoundaryCondition.inf_refines_right B₁ B₂) x = 0 := by
  constructor
  · intro h
    constructor
    · have hfst := congrArg Prod.fst h
      simpa using hfst
    · have hsnd := congrArg Prod.snd h
      simpa using hsnd
  · rintro ⟨hleft, hright⟩
    change
      (mapOfRefines (EichlerBoundaryCondition.inf_refines_left B₁ B₂) x,
        mapOfRefines (EichlerBoundaryCondition.inf_refines_right B₁ B₂) x) =
        (0, 0)
    exact Prod.ext hleft hright

theorem infToProduct_of_eq_zero_iff
    (B₁ B₂ : EichlerBoundaryCondition k) (Ψ : EichlerCocycle k) :
    infToProduct B₁ B₂
        (of (B := EichlerBoundaryCondition.inf B₁ B₂) Ψ) = 0 ↔
      (∃ carrier : ℍ → ℂ,
        B₁.allowed carrier ∧ Ψ = boundaryEichlerCocycle k carrier) ∧
      (∃ carrier : ℍ → ℂ,
        B₂.allowed carrier ∧ Ψ = boundaryEichlerCocycle k carrier) := by
  rw [infToProduct_eq_zero_iff]
  constructor
  · rintro ⟨hleft, hright⟩
    constructor
    · exact (mapOfRefines_of_eq_zero_iff
        (EichlerBoundaryCondition.inf_refines_left B₁ B₂) Ψ).mp hleft
    · exact (mapOfRefines_of_eq_zero_iff
        (EichlerBoundaryCondition.inf_refines_right B₁ B₂) Ψ).mp hright
  · rintro ⟨hleft, hright⟩
    constructor
    · exact (mapOfRefines_of_eq_zero_iff
        (EichlerBoundaryCondition.inf_refines_left B₁ B₂) Ψ).mpr hleft
    · exact (mapOfRefines_of_eq_zero_iff
        (EichlerBoundaryCondition.inf_refines_right B₁ B₂) Ψ).mpr hright

/--
The quotient for the sum of two boundary conditions receives an additive map
from the product of the two individual relative quotients.
-/
noncomputable def productToSup (B₁ B₂ : EichlerBoundaryCondition k) :
    RelativeEichlerCohomologyClass B₁ × RelativeEichlerCohomologyClass B₂ →+
      RelativeEichlerCohomologyClass (EichlerBoundaryCondition.sup B₁ B₂) where
  toFun := fun x =>
    mapOfRefines (EichlerBoundaryCondition.refines_sup_left B₁ B₂) x.1 +
      mapOfRefines (EichlerBoundaryCondition.refines_sup_right B₁ B₂) x.2
  map_zero' := by
    change
      (0 : RelativeEichlerCohomologyClass (EichlerBoundaryCondition.sup B₁ B₂)) +
        0 = 0
    simp
  map_add' := by
    intro x y
    change
      mapOfRefines (EichlerBoundaryCondition.refines_sup_left B₁ B₂) (x.1 + y.1) +
        mapOfRefines (EichlerBoundaryCondition.refines_sup_right B₁ B₂) (x.2 + y.2) =
      (mapOfRefines (EichlerBoundaryCondition.refines_sup_left B₁ B₂) x.1 +
        mapOfRefines (EichlerBoundaryCondition.refines_sup_right B₁ B₂) x.2) +
      (mapOfRefines (EichlerBoundaryCondition.refines_sup_left B₁ B₂) y.1 +
        mapOfRefines (EichlerBoundaryCondition.refines_sup_right B₁ B₂) y.2)
    simp only [map_add]
    abel

@[simp]
theorem productToSup_of
    (B₁ B₂ : EichlerBoundaryCondition k) (Ψ Φ : EichlerCocycle k) :
    productToSup B₁ B₂ (of (B := B₁) Ψ, of (B := B₂) Φ) =
      of (B := EichlerBoundaryCondition.sup B₁ B₂) (Ψ + Φ) :=
  rfl

theorem productToSup_of_eq_iff
    (B₁ B₂ : EichlerBoundaryCondition k)
    (Ψ₁ Ψ₂ Φ₁ Φ₂ : EichlerCocycle k) :
    productToSup B₁ B₂ (of (B := B₁) Ψ₁, of (B := B₂) Ψ₂) =
      productToSup B₁ B₂ (of (B := B₁) Φ₁, of (B := B₂) Φ₂) ↔
      RelativeEichlerCohomologous (EichlerBoundaryCondition.sup B₁ B₂)
        (Ψ₁ + Ψ₂) (Φ₁ + Φ₂) := by
  change
    of (B := EichlerBoundaryCondition.sup B₁ B₂) (Ψ₁ + Ψ₂) =
      of (B := EichlerBoundaryCondition.sup B₁ B₂) (Φ₁ + Φ₂) ↔
      RelativeEichlerCohomologous (EichlerBoundaryCondition.sup B₁ B₂)
        (Ψ₁ + Ψ₂) (Φ₁ + Φ₂)
  exact of_eq_iff_relative

theorem productToSup_left_zero
    (B₁ B₂ : EichlerBoundaryCondition k)
    (x : RelativeEichlerCohomologyClass B₁) :
    productToSup B₁ B₂ (x, 0) =
      mapOfRefines (EichlerBoundaryCondition.refines_sup_left B₁ B₂) x := by
  refine Quotient.inductionOn x ?_
  intro Ψ
  change of (B := EichlerBoundaryCondition.sup B₁ B₂) (Ψ + 0) =
    of (B := EichlerBoundaryCondition.sup B₁ B₂) Ψ
  simp

theorem productToSup_zero_right
    (B₁ B₂ : EichlerBoundaryCondition k)
    (x : RelativeEichlerCohomologyClass B₂) :
    productToSup B₁ B₂ (0, x) =
      mapOfRefines (EichlerBoundaryCondition.refines_sup_right B₁ B₂) x := by
  refine Quotient.inductionOn x ?_
  intro Ψ
  change of (B := EichlerBoundaryCondition.sup B₁ B₂) (0 + Ψ) =
    of (B := EichlerBoundaryCondition.sup B₁ B₂) Ψ
  simp

theorem productToSup_of_eq_zero_iff
    (B₁ B₂ : EichlerBoundaryCondition k) (Ψ Φ : EichlerCocycle k) :
    productToSup B₁ B₂ (of (B := B₁) Ψ, of (B := B₂) Φ) = 0 ↔
      ∃ carrier : ℍ → ℂ,
        (EichlerBoundaryCondition.sup B₁ B₂).allowed carrier ∧
          Ψ + Φ = boundaryEichlerCocycle k carrier := by
  change of (B := EichlerBoundaryCondition.sup B₁ B₂) (Ψ + Φ) = 0 ↔
    ∃ carrier : ℍ → ℂ,
      (EichlerBoundaryCondition.sup B₁ B₂).allowed carrier ∧
        Ψ + Φ = boundaryEichlerCocycle k carrier
  exact eq_zero_iff_allowed_boundary (B := EichlerBoundaryCondition.sup B₁ B₂) (Ψ + Φ)

/--
The inverse comparison map for the unrestricted relative quotient: an
absolute Eichler class can be read as a relative class when every boundary
carrier is allowed.
-/
noncomputable def ofAbsoluteAll (k : ℤ) :
    EichlerCohomologyClass k →+ RelativeEichlerCohomologyClass
      (EichlerBoundaryCondition.all k) where
  toFun := Quotient.lift
    (fun Ψ : EichlerCocycle k =>
      of (B := EichlerBoundaryCondition.all k) Ψ)
    (fun Ψ Φ h =>
      of_eq_of_relative ((relative_all_iff_cohomologous Ψ Φ).mpr h))
  map_zero' := rfl
  map_add' := by
    intro x y
    refine Quotient.inductionOn₂ x y ?_
    intro Ψ Φ
    rfl

@[simp]
theorem ofAbsoluteAll_of (k : ℤ) (Ψ : EichlerCocycle k) :
    ofAbsoluteAll k (EichlerCohomologyClass.of Ψ) =
      of (B := EichlerBoundaryCondition.all k) Ψ :=
  rfl

theorem ofAbsoluteAll_toAbsolute_all
    (k : ℤ)
    (x : RelativeEichlerCohomologyClass (EichlerBoundaryCondition.all k)) :
    ofAbsoluteAll k (toAbsolute (EichlerBoundaryCondition.all k) x) = x := by
  refine Quotient.inductionOn x ?_
  intro Ψ
  rfl

theorem toAbsolute_all_ofAbsoluteAll
    (k : ℤ) (x : EichlerCohomologyClass k) :
    toAbsolute (EichlerBoundaryCondition.all k) (ofAbsoluteAll k x) = x := by
  refine Quotient.inductionOn x ?_
  intro Ψ
  rfl

/--
The unrestricted relative quotient is additively equivalent to the absolute
Eichler cohomology quotient.  This upgrades
`relative_all_iff_cohomologous` from a relation-level statement to an actual
quotient-level equivalence.
-/
noncomputable def allAddEquivAbsolute (k : ℤ) :
    RelativeEichlerCohomologyClass (EichlerBoundaryCondition.all k) ≃+
      EichlerCohomologyClass k where
  toFun := toAbsolute (EichlerBoundaryCondition.all k)
  invFun := ofAbsoluteAll k
  left_inv := ofAbsoluteAll_toAbsolute_all k
  right_inv := toAbsolute_all_ofAbsoluteAll k
  map_add' := by
    intro x y
    exact (toAbsolute (EichlerBoundaryCondition.all k)).map_add x y

@[simp]
theorem allAddEquivAbsolute_apply
    (k : ℤ)
    (x : RelativeEichlerCohomologyClass (EichlerBoundaryCondition.all k)) :
    allAddEquivAbsolute k x = toAbsolute (EichlerBoundaryCondition.all k) x :=
  rfl

@[simp]
theorem allAddEquivAbsolute_symm_apply
    (k : ℤ) (x : EichlerCohomologyClass k) :
    (allAddEquivAbsolute k).symm x = ofAbsoluteAll k x :=
  rfl

/--
The general refinement map to the unrestricted relative quotient recovers
`toAbsolute` after identifying the unrestricted relative quotient with the
absolute quotient.
-/
theorem allAddEquivAbsolute_mapOfRefines_toAll
    {B : EichlerBoundaryCondition k}
    (x : RelativeEichlerCohomologyClass B) :
    allAddEquivAbsolute k
        (mapOfRefines (EichlerBoundaryCondition.Refines.toAll B) x) =
      toAbsolute B x := by
  refine Quotient.inductionOn x ?_
  intro Ψ
  rfl

end RelativeEichlerCohomologyClass

/--
Realization with an allowed carrier.  This is the relative/parabolic analogue
of `IsEichlerPeriodCocycle`: realized cocycles vanish in the relative quotient
only when the realizing carrier is allowed by the chosen boundary condition.
-/
def IsAllowedEichlerPeriodCocycle {k : ℤ}
    (B : EichlerBoundaryCondition k) (_f : ℍ → ℂ) (Ψ : EichlerCocycle k) : Prop :=
  ∃ carrier : ℍ → ℂ, B.allowed carrier ∧
    ∀ γ : SL(2, ℤ), Ψ.c γ = carrier ∣[2 - k] γ - carrier

theorem IsAllowedEichlerPeriodCocycle_iff_relative_class_zero {k : ℤ}
    {B : EichlerBoundaryCondition k} {f : ℍ → ℂ} {Ψ : EichlerCocycle k} :
    IsAllowedEichlerPeriodCocycle B f Ψ ↔
      RelativeEichlerCohomologyClass.of (B := B) Ψ = 0 := by
  constructor
  · rintro ⟨carrier, hallowed, hcarrier⟩
    rw [RelativeEichlerCohomologyClass.eq_zero_iff_allowed_boundary]
    refine ⟨carrier, hallowed, ?_⟩
    ext γ τ
    exact congrFun (hcarrier γ) τ
  · intro hclass
    rw [RelativeEichlerCohomologyClass.eq_zero_iff_allowed_boundary] at hclass
    rcases hclass with ⟨carrier, hallowed, hcarrier⟩
    refine ⟨carrier, hallowed, ?_⟩
    intro γ
    rw [hcarrier]
    rfl

/--
An additive invariant of Eichler cocycles that kills only the boundaries
allowed by a chosen relative boundary condition.

This is the relative/parabolic analogue of `EichlerCohomologyInvariant`.
Unlike the absolute version, such an invariant may still see cocycles whose
realizing carriers are not allowed by `B`.
-/
structure RelativeEichlerCohomologyInvariant {k : ℤ}
    (B : EichlerBoundaryCondition k) (A : Type*) [AddCommGroup A] where
  /-- The additive cocycle-level invariant. -/
  map : EichlerCocycle k →+ A
  /-- The invariant vanishes on allowed Eichler boundaries. -/
  allowed_boundary_zero :
    ∀ carrier : ℍ → ℂ, B.allowed carrier → map (boundaryEichlerCocycle k carrier) = 0

namespace RelativeEichlerCohomologyInvariant

variable {k : ℤ} {B : EichlerBoundaryCondition k} {A : Type*} [AddCommGroup A]

/-- Allowed-boundary-killing invariants are constant on relative cohomology classes. -/
theorem eq_of_relative
    (I : RelativeEichlerCohomologyInvariant B A)
    {Ψ Φ : EichlerCocycle k}
    (h : RelativeEichlerCohomologous B Ψ Φ) :
    I.map Ψ = I.map Φ := by
  rcases h with ⟨carrier, hallowed, hcarrier⟩
  have hmap : I.map (Ψ - Φ) = I.map (boundaryEichlerCocycle k carrier) :=
    congrArg I.map hcarrier
  rw [map_sub, I.allowed_boundary_zero carrier hallowed] at hmap
  exact sub_eq_zero.mp hmap

/-- The descended additive homomorphism on relative Eichler cohomology classes. -/
noncomputable def lift (I : RelativeEichlerCohomologyInvariant B A) :
    RelativeEichlerCohomologyClass B →+ A where
  toFun := Quotient.lift I.map (fun Ψ Φ h => I.eq_of_relative h)
  map_zero' := by
    change I.map (0 : EichlerCocycle k) = 0
    simp
  map_add' := by
    intro x y
    refine Quotient.inductionOn₂ x y ?_
    intro Ψ Φ
    change I.map (Ψ + Φ) = I.map Ψ + I.map Φ
    exact I.map.map_add Ψ Φ

@[simp]
theorem lift_of (I : RelativeEichlerCohomologyInvariant B A) (Ψ : EichlerCocycle k) :
    I.lift (RelativeEichlerCohomologyClass.of (B := B) Ψ) = I.map Ψ :=
  rfl

theorem map_allowed_boundary_zero
    (I : RelativeEichlerCohomologyInvariant B A)
    (carrier : ℍ → ℂ) (hallowed : B.allowed carrier) :
    I.lift (RelativeEichlerCohomologyClass.of (B := B)
      (boundaryEichlerCocycle k carrier)) = 0 :=
  I.allowed_boundary_zero carrier hallowed

theorem map_allowed_realized_zero
    (I : RelativeEichlerCohomologyInvariant B A)
    {f : ℍ → ℂ} {Ψ : EichlerCocycle k}
    (hΨ : IsAllowedEichlerPeriodCocycle B f Ψ) :
    I.lift (RelativeEichlerCohomologyClass.of (B := B) Ψ) = 0 := by
  rw [IsAllowedEichlerPeriodCocycle_iff_relative_class_zero.mp hΨ]
  exact I.lift.map_zero

/--
An invariant for a coarser boundary condition is also an invariant for any
finer boundary condition.
-/
def restrictOfRefines
    {B₁ B₂ : EichlerBoundaryCondition k}
    (I : RelativeEichlerCohomologyInvariant B₂ A)
    (h : EichlerBoundaryCondition.Refines B₁ B₂) :
    RelativeEichlerCohomologyInvariant B₁ A where
  map := I.map
  allowed_boundary_zero := fun carrier hallowed =>
    I.allowed_boundary_zero carrier (h carrier hallowed)

@[simp]
theorem restrictOfRefines_map
    {B₁ B₂ : EichlerBoundaryCondition k}
    (I : RelativeEichlerCohomologyInvariant B₂ A)
    (h : EichlerBoundaryCondition.Refines B₁ B₂) :
    (I.restrictOfRefines h).map = I.map :=
  rfl

/-- Restricting an invariant along the identity refinement changes nothing. -/
theorem restrictOfRefines_refl
    (I : RelativeEichlerCohomologyInvariant B A) :
    I.restrictOfRefines (EichlerBoundaryCondition.Refines.refl B) = I := by
  cases I
  rfl

/--
Restriction of invariants is functorial with respect to composition of
boundary-condition refinements.
-/
theorem restrictOfRefines_trans
    {B₁ B₂ B₃ : EichlerBoundaryCondition k}
    (I : RelativeEichlerCohomologyInvariant B₃ A)
    (h₁₂ : EichlerBoundaryCondition.Refines B₁ B₂)
    (h₂₃ : EichlerBoundaryCondition.Refines B₂ B₃) :
    (I.restrictOfRefines h₂₃).restrictOfRefines h₁₂ =
      I.restrictOfRefines (EichlerBoundaryCondition.Refines.trans h₁₂ h₂₃) := by
  cases I
  rfl

/--
The lift of a restricted invariant agrees with the original lift after the
canonical refinement map between relative quotients.
-/
theorem restrictOfRefines_lift_eq_lift_mapOfRefines
    {B₁ B₂ : EichlerBoundaryCondition k}
    (I : RelativeEichlerCohomologyInvariant B₂ A)
    (h : EichlerBoundaryCondition.Refines B₁ B₂)
    (x : RelativeEichlerCohomologyClass B₁) :
    (I.restrictOfRefines h).lift x =
      I.lift (RelativeEichlerCohomologyClass.mapOfRefines h x) := by
  refine Quotient.inductionOn x ?_
  intro Ψ
  rfl

/--
The same compatibility, stated for the additive equivalence induced by
mutual refinement.
-/
theorem restrictOfRefines_lift_eq_lift_addEquivOfRefines
    {B₁ B₂ : EichlerBoundaryCondition k}
    (I : RelativeEichlerCohomologyInvariant B₂ A)
    (h₁₂ : EichlerBoundaryCondition.Refines B₁ B₂)
    (h₂₁ : EichlerBoundaryCondition.Refines B₂ B₁)
    (x : RelativeEichlerCohomologyClass B₁) :
    (I.restrictOfRefines h₁₂).lift x =
      I.lift (RelativeEichlerCohomologyClass.addEquivOfRefines h₁₂ h₂₁ x) :=
  I.restrictOfRefines_lift_eq_lift_mapOfRefines h₁₂ x

/--
If two mutually refined relative quotients carry the same cocycle-level
invariant, their descended values agree under the induced equivalence.
-/
theorem addEquivOfRefines_lift_eq
    {B₁ B₂ : EichlerBoundaryCondition k}
    (I₁ : RelativeEichlerCohomologyInvariant B₁ A)
    (I₂ : RelativeEichlerCohomologyInvariant B₂ A)
    (hmap : I₁.map = I₂.map)
    (h₁₂ : EichlerBoundaryCondition.Refines B₁ B₂)
    (h₂₁ : EichlerBoundaryCondition.Refines B₂ B₁)
    (x : RelativeEichlerCohomologyClass B₁) :
    I₂.lift (RelativeEichlerCohomologyClass.addEquivOfRefines h₁₂ h₂₁ x) =
      I₁.lift x := by
  refine Quotient.inductionOn x ?_
  intro Ψ
  change I₂.map Ψ = I₁.map Ψ
  rw [hmap]

/--
Pair two relative invariants into a product-valued invariant on the
intersection of their boundary conditions.
-/
def pairOnInf
    {B₁ B₂ : EichlerBoundaryCondition k}
    {A₁ A₂ : Type*} [AddCommGroup A₁] [AddCommGroup A₂]
    (I₁ : RelativeEichlerCohomologyInvariant B₁ A₁)
    (I₂ : RelativeEichlerCohomologyInvariant B₂ A₂) :
    RelativeEichlerCohomologyInvariant (EichlerBoundaryCondition.inf B₁ B₂)
      (A₁ × A₂) where
  map :=
    { toFun := fun Ψ => (I₁.map Ψ, I₂.map Ψ)
      map_zero' := by
        ext <;> simp
      map_add' := by
        intro Ψ Φ
        ext <;> simp }
  allowed_boundary_zero := by
    intro carrier hallowed
    ext
    · exact I₁.allowed_boundary_zero carrier hallowed.1
    · exact I₂.allowed_boundary_zero carrier hallowed.2

@[simp]
theorem pairOnInf_map
    {B₁ B₂ : EichlerBoundaryCondition k}
    {A₁ A₂ : Type*} [AddCommGroup A₁] [AddCommGroup A₂]
    (I₁ : RelativeEichlerCohomologyInvariant B₁ A₁)
    (I₂ : RelativeEichlerCohomologyInvariant B₂ A₂)
    (Ψ : EichlerCocycle k) :
    (I₁.pairOnInf I₂).map Ψ = (I₁.map Ψ, I₂.map Ψ) :=
  rfl

/--
The lift of a paired invariant is the pair of the two individual lifted
invariants after projecting from the meet quotient to each quotient.
-/
theorem pairOnInf_lift
    {B₁ B₂ : EichlerBoundaryCondition k}
    {A₁ A₂ : Type*} [AddCommGroup A₁] [AddCommGroup A₂]
    (I₁ : RelativeEichlerCohomologyInvariant B₁ A₁)
    (I₂ : RelativeEichlerCohomologyInvariant B₂ A₂)
    (x : RelativeEichlerCohomologyClass (EichlerBoundaryCondition.inf B₁ B₂)) :
    (I₁.pairOnInf I₂).lift x =
      (I₁.lift
          (RelativeEichlerCohomologyClass.mapOfRefines
            (EichlerBoundaryCondition.inf_refines_left B₁ B₂) x),
        I₂.lift
          (RelativeEichlerCohomologyClass.mapOfRefines
            (EichlerBoundaryCondition.inf_refines_right B₁ B₂) x)) := by
  refine Quotient.inductionOn x ?_
  intro Ψ
  rfl

@[simp]
theorem pairOnInf_lift_of
    {B₁ B₂ : EichlerBoundaryCondition k}
    {A₁ A₂ : Type*} [AddCommGroup A₁] [AddCommGroup A₂]
    (I₁ : RelativeEichlerCohomologyInvariant B₁ A₁)
    (I₂ : RelativeEichlerCohomologyInvariant B₂ A₂)
    (Ψ : EichlerCocycle k) :
    (I₁.pairOnInf I₂).lift
        (RelativeEichlerCohomologyClass.of
          (B := EichlerBoundaryCondition.inf B₁ B₂) Ψ) =
      (I₁.map Ψ, I₂.map Ψ) :=
  rfl

/--
The meet invariant factors through the canonical product observer map.
-/
theorem pairOnInf_lift_infToProduct
    {B₁ B₂ : EichlerBoundaryCondition k}
    {A₁ A₂ : Type*} [AddCommGroup A₁] [AddCommGroup A₂]
    (I₁ : RelativeEichlerCohomologyInvariant B₁ A₁)
    (I₂ : RelativeEichlerCohomologyInvariant B₂ A₂)
    (x : RelativeEichlerCohomologyClass (EichlerBoundaryCondition.inf B₁ B₂)) :
    (I₁.pairOnInf I₂).lift x =
      (I₁.lift (RelativeEichlerCohomologyClass.infToProduct B₁ B₂ x).1,
        I₂.lift (RelativeEichlerCohomologyClass.infToProduct B₁ B₂ x).2) := by
  rw [I₁.pairOnInf_lift I₂ x]
  rfl

/--
Product-valued meet invariants are equal exactly when both component
invariants are equal after projection to the two observer quotients.
-/
theorem pairOnInf_lift_eq_iff
    {B₁ B₂ : EichlerBoundaryCondition k}
    {A₁ A₂ : Type*} [AddCommGroup A₁] [AddCommGroup A₂]
    (I₁ : RelativeEichlerCohomologyInvariant B₁ A₁)
    (I₂ : RelativeEichlerCohomologyInvariant B₂ A₂)
    (x y : RelativeEichlerCohomologyClass (EichlerBoundaryCondition.inf B₁ B₂)) :
    (I₁.pairOnInf I₂).lift x = (I₁.pairOnInf I₂).lift y ↔
      I₁.lift
          (RelativeEichlerCohomologyClass.mapOfRefines
            (EichlerBoundaryCondition.inf_refines_left B₁ B₂) x) =
        I₁.lift
          (RelativeEichlerCohomologyClass.mapOfRefines
            (EichlerBoundaryCondition.inf_refines_left B₁ B₂) y) ∧
      I₂.lift
          (RelativeEichlerCohomologyClass.mapOfRefines
            (EichlerBoundaryCondition.inf_refines_right B₁ B₂) x) =
        I₂.lift
          (RelativeEichlerCohomologyClass.mapOfRefines
            (EichlerBoundaryCondition.inf_refines_right B₁ B₂) y) := by
  rw [I₁.pairOnInf_lift I₂ x, I₁.pairOnInf_lift I₂ y]
  constructor
  · intro h
    exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
  · rintro ⟨hleft, hright⟩
    exact Prod.ext hleft hright

/--
A product-valued meet invariant vanishes exactly when both component
invariants vanish after projection.
-/
theorem pairOnInf_lift_eq_zero_iff
    {B₁ B₂ : EichlerBoundaryCondition k}
    {A₁ A₂ : Type*} [AddCommGroup A₁] [AddCommGroup A₂]
    (I₁ : RelativeEichlerCohomologyInvariant B₁ A₁)
    (I₂ : RelativeEichlerCohomologyInvariant B₂ A₂)
    (x : RelativeEichlerCohomologyClass (EichlerBoundaryCondition.inf B₁ B₂)) :
    (I₁.pairOnInf I₂).lift x = 0 ↔
      I₁.lift
          (RelativeEichlerCohomologyClass.mapOfRefines
            (EichlerBoundaryCondition.inf_refines_left B₁ B₂) x) = 0 ∧
      I₂.lift
          (RelativeEichlerCohomologyClass.mapOfRefines
            (EichlerBoundaryCondition.inf_refines_right B₁ B₂) x) = 0 := by
  rw [I₁.pairOnInf_lift I₂ x]
  constructor
  · intro h
    exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
  · rintro ⟨hleft, hright⟩
    exact Prod.ext hleft hright

/--
If a cocycle-level additive map kills all `B₁`-allowed and all `B₂`-allowed
boundaries, then it kills boundaries allowed by the sum condition.
-/
def ofSupBoundaryZero
    {B₁ B₂ : EichlerBoundaryCondition k}
    (map : EichlerCocycle k →+ A)
    (h₁ : ∀ carrier : ℍ → ℂ,
      B₁.allowed carrier → map (boundaryEichlerCocycle k carrier) = 0)
    (h₂ : ∀ carrier : ℍ → ℂ,
      B₂.allowed carrier → map (boundaryEichlerCocycle k carrier) = 0) :
    RelativeEichlerCohomologyInvariant (EichlerBoundaryCondition.sup B₁ B₂) A where
  map := map
  allowed_boundary_zero := by
    intro carrier hallowed
    rcases hallowed with ⟨F₁, F₂, hF₁, hF₂, hcarrier⟩
    rw [hcarrier, boundaryEichlerCocycle_add, map.map_add, h₁ F₁ hF₁, h₂ F₂ hF₂]
    simp

@[simp]
theorem ofSupBoundaryZero_map
    {B₁ B₂ : EichlerBoundaryCondition k}
    (map : EichlerCocycle k →+ A)
    (h₁ : ∀ carrier : ℍ → ℂ,
      B₁.allowed carrier → map (boundaryEichlerCocycle k carrier) = 0)
    (h₂ : ∀ carrier : ℍ → ℂ,
      B₂.allowed carrier → map (boundaryEichlerCocycle k carrier) = 0) :
    (ofSupBoundaryZero (B₁ := B₁) (B₂ := B₂) map h₁ h₂).map = map :=
  rfl

/--
Glue two relative invariants with the same cocycle-level map into an invariant
on the joined boundary condition.
-/
def glueOnSup
    {B₁ B₂ : EichlerBoundaryCondition k}
    (I₁ : RelativeEichlerCohomologyInvariant B₁ A)
    (I₂ : RelativeEichlerCohomologyInvariant B₂ A)
    (hmap : I₁.map = I₂.map) :
    RelativeEichlerCohomologyInvariant (EichlerBoundaryCondition.sup B₁ B₂) A :=
  ofSupBoundaryZero I₁.map I₁.allowed_boundary_zero (by
    intro carrier hallowed
    have h₂ := I₂.allowed_boundary_zero carrier hallowed
    simpa [hmap] using h₂)

@[simp]
theorem glueOnSup_map
    {B₁ B₂ : EichlerBoundaryCondition k}
    (I₁ : RelativeEichlerCohomologyInvariant B₁ A)
    (I₂ : RelativeEichlerCohomologyInvariant B₂ A)
    (hmap : I₁.map = I₂.map) :
    (I₁.glueOnSup I₂ hmap).map = I₁.map :=
  rfl

theorem glueOnSup_lift_left
    {B₁ B₂ : EichlerBoundaryCondition k}
    (I₁ : RelativeEichlerCohomologyInvariant B₁ A)
    (I₂ : RelativeEichlerCohomologyInvariant B₂ A)
    (hmap : I₁.map = I₂.map)
    (x : RelativeEichlerCohomologyClass B₁) :
    (I₁.glueOnSup I₂ hmap).lift
        (RelativeEichlerCohomologyClass.mapOfRefines
          (EichlerBoundaryCondition.refines_sup_left B₁ B₂) x) =
      I₁.lift x := by
  refine Quotient.inductionOn x ?_
  intro Ψ
  rfl

theorem glueOnSup_lift_right
    {B₁ B₂ : EichlerBoundaryCondition k}
    (I₁ : RelativeEichlerCohomologyInvariant B₁ A)
    (I₂ : RelativeEichlerCohomologyInvariant B₂ A)
    (hmap : I₁.map = I₂.map)
    (x : RelativeEichlerCohomologyClass B₂) :
    (I₁.glueOnSup I₂ hmap).lift
        (RelativeEichlerCohomologyClass.mapOfRefines
          (EichlerBoundaryCondition.refines_sup_right B₁ B₂) x) =
      I₂.lift x := by
  refine Quotient.inductionOn x ?_
  intro Ψ
  change I₁.map Ψ = I₂.map Ψ
  rw [hmap]

@[simp]
theorem glueOnSup_lift_of
    {B₁ B₂ : EichlerBoundaryCondition k}
    (I₁ : RelativeEichlerCohomologyInvariant B₁ A)
    (I₂ : RelativeEichlerCohomologyInvariant B₂ A)
    (hmap : I₁.map = I₂.map)
    (Ψ : EichlerCocycle k) :
    (I₁.glueOnSup I₂ hmap).lift
        (RelativeEichlerCohomologyClass.of
          (B := EichlerBoundaryCondition.sup B₁ B₂) Ψ) =
      I₁.map Ψ :=
  rfl

theorem glueOnSup_lift_of_eq_right
    {B₁ B₂ : EichlerBoundaryCondition k}
    (I₁ : RelativeEichlerCohomologyInvariant B₁ A)
    (I₂ : RelativeEichlerCohomologyInvariant B₂ A)
    (hmap : I₁.map = I₂.map)
    (Ψ : EichlerCocycle k) :
    (I₁.glueOnSup I₂ hmap).lift
        (RelativeEichlerCohomologyClass.of
          (B := EichlerBoundaryCondition.sup B₁ B₂) Ψ) =
      I₂.map Ψ := by
  change I₁.map Ψ = I₂.map Ψ
  rw [hmap]

/--
The lift of a glued invariant evaluates quotient fusion as the sum of the
two component lifted invariant values.
-/
theorem glueOnSup_lift_productToSup
    {B₁ B₂ : EichlerBoundaryCondition k}
    (I₁ : RelativeEichlerCohomologyInvariant B₁ A)
    (I₂ : RelativeEichlerCohomologyInvariant B₂ A)
    (hmap : I₁.map = I₂.map)
    (x : RelativeEichlerCohomologyClass B₁ × RelativeEichlerCohomologyClass B₂) :
    (I₁.glueOnSup I₂ hmap).lift
        (RelativeEichlerCohomologyClass.productToSup B₁ B₂ x) =
      I₁.lift x.1 + I₂.lift x.2 := by
  rcases x with ⟨x₁, x₂⟩
  refine Quotient.inductionOn x₁ ?_
  intro Ψ
  refine Quotient.inductionOn x₂ ?_
  intro Φ
  change I₁.map (Ψ + Φ) = I₁.map Ψ + I₂.map Φ
  rw [I₁.map.map_add]
  have hΦ : I₁.map Φ = I₂.map Φ := by
    rw [hmap]
  rw [hΦ]

@[simp]
theorem glueOnSup_lift_productToSup_of
    {B₁ B₂ : EichlerBoundaryCondition k}
    (I₁ : RelativeEichlerCohomologyInvariant B₁ A)
    (I₂ : RelativeEichlerCohomologyInvariant B₂ A)
    (hmap : I₁.map = I₂.map)
    (Ψ Φ : EichlerCocycle k) :
    (I₁.glueOnSup I₂ hmap).lift
        (RelativeEichlerCohomologyClass.productToSup B₁ B₂
          (RelativeEichlerCohomologyClass.of (B := B₁) Ψ,
            RelativeEichlerCohomologyClass.of (B := B₂) Φ)) =
      I₁.map Ψ + I₂.map Φ := by
  rw [I₁.glueOnSup_lift_productToSup I₂ hmap]
  rfl

/--
Equality after evaluating a glued invariant on quotient fusion is equality
of the two summed component invariant values.
-/
theorem glueOnSup_lift_productToSup_eq_iff
    {B₁ B₂ : EichlerBoundaryCondition k}
    (I₁ : RelativeEichlerCohomologyInvariant B₁ A)
    (I₂ : RelativeEichlerCohomologyInvariant B₂ A)
    (hmap : I₁.map = I₂.map)
    (x y : RelativeEichlerCohomologyClass B₁ ×
      RelativeEichlerCohomologyClass B₂) :
    (I₁.glueOnSup I₂ hmap).lift
        (RelativeEichlerCohomologyClass.productToSup B₁ B₂ x) =
      (I₁.glueOnSup I₂ hmap).lift
        (RelativeEichlerCohomologyClass.productToSup B₁ B₂ y) ↔
      I₁.lift x.1 + I₂.lift x.2 =
        I₁.lift y.1 + I₂.lift y.2 := by
  rw [I₁.glueOnSup_lift_productToSup I₂ hmap x,
    I₁.glueOnSup_lift_productToSup I₂ hmap y]

/--
Vanishing after evaluating a glued invariant on quotient fusion is vanishing
of the summed component invariant values.
-/
theorem glueOnSup_lift_productToSup_eq_zero_iff
    {B₁ B₂ : EichlerBoundaryCondition k}
    (I₁ : RelativeEichlerCohomologyInvariant B₁ A)
    (I₂ : RelativeEichlerCohomologyInvariant B₂ A)
    (hmap : I₁.map = I₂.map)
    (x : RelativeEichlerCohomologyClass B₁ ×
      RelativeEichlerCohomologyClass B₂) :
    (I₁.glueOnSup I₂ hmap).lift
        (RelativeEichlerCohomologyClass.productToSup B₁ B₂ x) = 0 ↔
      I₁.lift x.1 + I₂.lift x.2 = 0 := by
  rw [I₁.glueOnSup_lift_productToSup I₂ hmap x]

end RelativeEichlerCohomologyInvariant

/--
In the current function-valued coefficient module, the realization predicate
is exactly the statement that the cocycle is zero in Eichler cohomology.

This is a useful diagnostic: nontrivial Eichler/Manin period classes will need
a refined coefficient module or relative/parabolic quotient, because realized
function-valued boundaries vanish in this quotient by construction.
-/
theorem IsEichlerPeriodCocycle_iff_class_zero {k : ℤ} {f : ℍ → ℂ}
    {Ψ : EichlerCocycle k} :
    IsEichlerPeriodCocycle k f Ψ ↔ EichlerCohomologyClass.of Ψ = 0 := by
  constructor
  · rintro ⟨carrier, hcarrier⟩
    rw [EichlerCohomologyClass.eq_zero_iff_boundary]
    refine ⟨carrier, ?_⟩
    ext γ τ
    exact congrFun (hcarrier γ) τ
  · intro hclass
    rw [EichlerCohomologyClass.eq_zero_iff_boundary] at hclass
    rcases hclass with ⟨carrier, hcarrier⟩
    refine ⟨carrier, ?_⟩
    intro γ
    rw [hcarrier]
    rfl

/--
An additive invariant of Eichler cocycles that kills Eichler boundaries.
Such an invariant is exactly the kind of future period/parabolic obstruction
that can carry nontrivial information after descending to cohomology.
-/
structure EichlerCohomologyInvariant (k : ℤ) (A : Type*) [AddCommGroup A] where
  /-- The additive cocycle-level invariant. -/
  map : EichlerCocycle k →+ A
  /-- The invariant vanishes on ordinary Eichler boundaries. -/
  boundary_zero : ∀ carrier : ℍ → ℂ, map (boundaryEichlerCocycle k carrier) = 0

namespace EichlerCohomologyInvariant

variable {k : ℤ} {A : Type*} [AddCommGroup A]

/-- Boundary-killing additive invariants are constant on cohomologous cocycles. -/
theorem eq_of_cohomologous
    (I : EichlerCohomologyInvariant k A)
    {Ψ Φ : EichlerCocycle k}
    (h : EichlerCohomologous Ψ Φ) :
    I.map Ψ = I.map Φ := by
  rcases h with ⟨carrier, hcarrier⟩
  have hmap : I.map (Ψ - Φ) = I.map (boundaryEichlerCocycle k carrier) :=
    congrArg I.map hcarrier
  rw [map_sub, I.boundary_zero carrier] at hmap
  exact sub_eq_zero.mp hmap

/-- The descended additive homomorphism on Eichler cohomology classes. -/
noncomputable def lift (I : EichlerCohomologyInvariant k A) :
    EichlerCohomologyClass k →+ A where
  toFun := Quotient.lift I.map (fun Ψ Φ h => I.eq_of_cohomologous h)
  map_zero' := by
    change I.map (0 : EichlerCocycle k) = 0
    simp
  map_add' := by
    intro x y
    refine Quotient.inductionOn₂ x y ?_
    intro Ψ Φ
    change I.map (Ψ + Φ) = I.map Ψ + I.map Φ
    exact I.map.map_add Ψ Φ

@[simp]
theorem lift_of (I : EichlerCohomologyInvariant k A) (Ψ : EichlerCocycle k) :
    I.lift (EichlerCohomologyClass.of Ψ) = I.map Ψ :=
  rfl

theorem map_boundary_zero
    (I : EichlerCohomologyInvariant k A) (carrier : ℍ → ℂ) :
    I.lift (EichlerCohomologyClass.of (boundaryEichlerCocycle k carrier)) = 0 :=
  I.boundary_zero carrier

theorem map_realized_zero
    (I : EichlerCohomologyInvariant k A)
    {f : ℍ → ℂ} {Ψ : EichlerCocycle k}
    (hΨ : IsEichlerPeriodCocycle k f Ψ) :
    I.lift (EichlerCohomologyClass.of Ψ) = 0 := by
  rw [IsEichlerPeriodCocycle_iff_class_zero.mp hΨ]
  exact I.lift.map_zero

/-- An absolute boundary-killing invariant is automatically a relative invariant. -/
def toRelative
    (I : EichlerCohomologyInvariant k A) (B : EichlerBoundaryCondition k) :
    RelativeEichlerCohomologyInvariant B A where
  map := I.map
  allowed_boundary_zero := fun carrier _hallowed => I.boundary_zero carrier

@[simp]
theorem toRelative_map
    (I : EichlerCohomologyInvariant k A) (B : EichlerBoundaryCondition k) :
    (I.toRelative B).map = I.map :=
  rfl

theorem toRelative_lift_eq_lift_toAbsolute
    (I : EichlerCohomologyInvariant k A) (B : EichlerBoundaryCondition k)
    (x : RelativeEichlerCohomologyClass B) :
    (I.toRelative B).lift x =
      I.lift (RelativeEichlerCohomologyClass.toAbsolute B x) := by
  refine Quotient.inductionOn x ?_
  intro Ψ
  rfl

end EichlerCohomologyInvariant

namespace RelativeEichlerCohomologyInvariant

variable {k : ℤ} {A : Type*} [AddCommGroup A]

/--
A relative invariant for the unrestricted boundary condition is an absolute
Eichler cohomology invariant.
-/
def toAbsoluteAll
    (I : RelativeEichlerCohomologyInvariant (EichlerBoundaryCondition.all k) A) :
    EichlerCohomologyInvariant k A where
  map := I.map
  boundary_zero := fun carrier => I.allowed_boundary_zero carrier trivial

@[simp]
theorem toAbsoluteAll_map
    (I : RelativeEichlerCohomologyInvariant (EichlerBoundaryCondition.all k) A) :
    I.toAbsoluteAll.map = I.map :=
  rfl

/--
The absolute lift of an unrestricted relative invariant agrees with the
relative lift after sending absolute classes into the unrestricted relative
quotient.
-/
theorem toAbsoluteAll_lift_eq_lift_ofAbsoluteAll
    (I : RelativeEichlerCohomologyInvariant (EichlerBoundaryCondition.all k) A)
    (x : EichlerCohomologyClass k) :
    I.toAbsoluteAll.lift x =
      I.lift (RelativeEichlerCohomologyClass.ofAbsoluteAll k x) := by
  refine Quotient.inductionOn x ?_
  intro Ψ
  rfl

/--
Equivalence form of `toAbsoluteAll_lift_eq_lift_ofAbsoluteAll`.
-/
theorem toAbsoluteAll_lift_eq_lift_allAddEquivAbsolute_symm
    (I : RelativeEichlerCohomologyInvariant (EichlerBoundaryCondition.all k) A)
    (x : EichlerCohomologyClass k) :
    I.toAbsoluteAll.lift x =
      I.lift ((RelativeEichlerCohomologyClass.allAddEquivAbsolute k).symm x) :=
  I.toAbsoluteAll_lift_eq_lift_ofAbsoluteAll x

end RelativeEichlerCohomologyInvariant

/--
An `EichlerIntegral.EichlerData` package gives a realized
`EichlerCocycle`: its period function is exactly `F ∣[2-k] γ - F`.
-/
theorem eichlerDataCocycle_isEichlerPeriodCocycle {k : ℕ}
    (data : EichlerIntegral.EichlerData k) :
    IsEichlerPeriodCocycle (k : ℤ) data.f (eichlerDataCocycle data) := by
  refine ⟨data.F, ?_⟩
  intro γ
  exact data.periodFunction_eq_slash_sub γ

/--
Every concrete `EichlerData` cocycle is zero in the present function-valued
cohomology quotient, because its period function is represented as a boundary.
-/
theorem eichlerDataCocycle_class_zero {k : ℕ}
    (data : EichlerIntegral.EichlerData k) :
    EichlerCohomologyClass.of (eichlerDataCocycle data) = 0 :=
  IsEichlerPeriodCocycle_iff_class_zero.mp
    (eichlerDataCocycle_isEichlerPeriodCocycle data)

theorem EichlerCohomologyInvariant.map_eichlerDataCocycle_zero
    {k : ℕ} {A : Type*} [AddCommGroup A]
    (I : EichlerCohomologyInvariant (k : ℤ) A)
    (data : EichlerIntegral.EichlerData k) :
    I.lift (EichlerCohomologyClass.of (eichlerDataCocycle data)) = 0 :=
  I.map_realized_zero (eichlerDataCocycle_isEichlerPeriodCocycle data)

/-- Hecke action on an Eichler cochain, using the same coefficient formula as `heckeOp`. -/
noncomputable def heckeCochainOp
    (p : ℕ) (hp : 0 < p) (k : ℤ) (Ψ : EichlerCocycle k) :
    SL(2, ℤ) → ℍ → ℂ :=
  fun γ => heckeOp p hp k (Ψ.c γ)

theorem heckeCochainOp_apply
    (p : ℕ) (hp : 0 < p) (k : ℤ) (Ψ : EichlerCocycle k)
    (γ : SL(2, ℤ)) :
    heckeCochainOp p hp k Ψ γ = fun τ =>
      ((p : ℂ) ^ (k - 1) * Ψ.c γ (posReal p hp • τ))
        + (1 / (p : ℂ)) * ∑ a ∈ Finset.range p,
            Ψ.c γ (heckePoint p hp a τ) := by
  rfl

theorem heckeCochainOp_zero
    (p : ℕ) (hp : 0 < p) (k : ℤ) (γ : SL(2, ℤ)) :
    heckeCochainOp p hp k (0 : EichlerCocycle k) γ = 0 := by
  simp [heckeCochainOp, heckeOp_zero]

theorem heckeCochainOp_add
    (p : ℕ) (hp : 0 < p) (k : ℤ)
    (Ψ Φ : EichlerCocycle k) (γ : SL(2, ℤ)) :
    heckeCochainOp p hp k (Ψ + Φ) γ =
      heckeCochainOp p hp k Ψ γ + heckeCochainOp p hp k Φ γ := by
  simp [heckeCochainOp, heckeOp_add]

theorem heckeCochainOp_neg
    (p : ℕ) (hp : 0 < p) (k : ℤ)
    (Ψ : EichlerCocycle k) (γ : SL(2, ℤ)) :
    heckeCochainOp p hp k (-Ψ) γ = -heckeCochainOp p hp k Ψ γ := by
  have h := heckeOp_smul p hp k (-1 : ℂ) (Ψ.c γ)
  simpa [heckeCochainOp] using h

theorem heckeCochainOp_sub
    (p : ℕ) (hp : 0 < p) (k : ℤ)
    (Ψ Φ : EichlerCocycle k) (γ : SL(2, ℤ)) :
    heckeCochainOp p hp k (Ψ - Φ) γ =
      heckeCochainOp p hp k Ψ γ - heckeCochainOp p hp k Φ γ := by
  change heckeCochainOp p hp k (Ψ + -Φ) γ =
    heckeCochainOp p hp k Ψ γ - heckeCochainOp p hp k Φ γ
  rw [heckeCochainOp_add, heckeCochainOp_neg]
  rfl

/--
Boundary-carrier compatibility needed for the coefficient-form Hecke cochain
to send the boundary of `carrier` to the boundary of `T_p carrier`.

This is deliberately a named interface: the Hecke operator here has source
weight `k`, while the Eichler boundary uses slash weight `2-k`, so this is not
the same statement as ordinary modular slash-invariance.
-/
def BoundaryCarrierHeckeSlashCompatible
    (p : ℕ) (hp : 0 < p) (k : ℤ) (carrier : ℍ → ℂ) : Prop :=
  ∀ γ : SL(2, ℤ),
    heckeOp p hp k (carrier ∣[2 - k] γ) =
      (heckeOp p hp k carrier) ∣[2 - k] γ

theorem BoundaryCarrierHeckeSlashCompatible.add
    (p : ℕ) (hp : 0 < p) (k : ℤ)
    {F G : ℍ → ℂ}
    (hF : BoundaryCarrierHeckeSlashCompatible p hp k F)
    (hG : BoundaryCarrierHeckeSlashCompatible p hp k G) :
    BoundaryCarrierHeckeSlashCompatible p hp k (F + G) := by
  intro γ
  calc
    heckeOp p hp k ((F + G) ∣[2 - k] γ)
        = heckeOp p hp k (F ∣[2 - k] γ) +
            heckeOp p hp k (G ∣[2 - k] γ) := by
          rw [SlashAction.add_slash, heckeOp_add]
    _ = (heckeOp p hp k F) ∣[2 - k] γ +
          (heckeOp p hp k G) ∣[2 - k] γ := by
          rw [hF γ, hG γ]
    _ = (heckeOp p hp k F + heckeOp p hp k G) ∣[2 - k] γ := by
          rw [SlashAction.add_slash]
    _ = (heckeOp p hp k (F + G)) ∣[2 - k] γ := by
          rw [heckeOp_add]

/--
A source cohomology class difference is compatible with the Hecke cochain if
every carrier witnessing that boundary difference satisfies the boundary
carrier slash-compatibility condition.
-/
def BoundaryClassHeckeSlashCompatible
    (p : ℕ) (hp : 0 < p) (k : ℤ) (Ψ Φ : EichlerCocycle k) : Prop :=
  ∀ carrier : ℍ → ℂ,
    Ψ - Φ = boundaryEichlerCocycle k carrier →
      BoundaryCarrierHeckeSlashCompatible p hp k carrier

/--
Relative Hecke compatibility for one boundary carrier: if the carrier is
allowed in the relative quotient, then its Hecke transform is still allowed
and the coefficient-form Hecke operator commutes with the boundary slash
action on that carrier.
-/
def RelativeBoundaryCarrierHeckeCompatible
    {k : ℤ} (B : EichlerBoundaryCondition k)
    (p : ℕ) (hp : 0 < p) (carrier : ℍ → ℂ) : Prop :=
  B.allowed carrier →
    B.allowed (heckeOp p hp k carrier) ∧
      BoundaryCarrierHeckeSlashCompatible p hp k carrier

/--
Relative Hecke compatibility for a source class difference: every allowed
carrier witnessing the relative boundary difference remains allowed after
`T_p`, and satisfies the slash-commutation condition needed by the Hecke
cochain boundary calculation.
-/
def RelativeBoundaryClassHeckeCompatible
    {k : ℤ} (B : EichlerBoundaryCondition k)
    (p : ℕ) (hp : 0 < p) (Ψ Φ : EichlerCocycle k) : Prop :=
  ∀ carrier : ℍ → ℂ,
    B.allowed carrier →
      Ψ - Φ = boundaryEichlerCocycle k carrier →
        B.allowed (heckeOp p hp k carrier) ∧
          BoundaryCarrierHeckeSlashCompatible p hp k carrier

/--
If `T_p` commutes with the coefficient slash action on a carrier `F`, then
the Hecke cochain operator sends the boundary of `F` to the boundary of
`T_p F`.
-/
theorem heckeCochainOp_boundary_eq_boundary_heckeOp_of_slash_commute
    (p : ℕ) (hp : 0 < p) (k : ℤ) (carrier : ℍ → ℂ)
    (hcomm : ∀ γ : SL(2, ℤ),
      heckeOp p hp k (carrier ∣[2 - k] γ) =
        (heckeOp p hp k carrier) ∣[2 - k] γ) :
    ∀ γ : SL(2, ℤ),
      heckeCochainOp p hp k (boundaryEichlerCocycle k carrier) γ =
        (boundaryEichlerCocycle k (heckeOp p hp k carrier)).c γ := by
  intro γ
  change heckeOp p hp k (carrier ∣[2 - k] γ - carrier) =
    (heckeOp p hp k carrier) ∣[2 - k] γ - heckeOp p hp k carrier
  rw [heckeOp_sub, hcomm γ]

/--
If the source difference is the boundary of `carrier`, and `T_p` commutes
with the coefficient slash action on that carrier, then the Hecke cochain
difference is the boundary of `T_p carrier`.
-/
theorem heckeCochainOp_difference_eq_boundary_heckeOp_of_slash_commute
    (p : ℕ) (hp : 0 < p) (k : ℤ)
    {Ψ Φ : EichlerCocycle k} (carrier : ℍ → ℂ)
    (hcarrier : Ψ - Φ = boundaryEichlerCocycle k carrier)
    (hcomm : ∀ γ : SL(2, ℤ),
      heckeOp p hp k (carrier ∣[2 - k] γ) =
        (heckeOp p hp k carrier) ∣[2 - k] γ) :
    ∀ γ : SL(2, ℤ),
      heckeCochainOp p hp k Ψ γ - heckeCochainOp p hp k Φ γ =
        (boundaryEichlerCocycle k (heckeOp p hp k carrier)).c γ := by
  intro γ
  calc
    heckeCochainOp p hp k Ψ γ - heckeCochainOp p hp k Φ γ
        = heckeCochainOp p hp k (Ψ - Φ) γ := by
            rw [heckeCochainOp_sub]
    _ = heckeCochainOp p hp k (boundaryEichlerCocycle k carrier) γ := by
            rw [hcarrier]
    _ = (boundaryEichlerCocycle k (heckeOp p hp k carrier)).c γ :=
        heckeCochainOp_boundary_eq_boundary_heckeOp_of_slash_commute
          p hp k carrier hcomm γ

/--
Quotient-level form: if two target cocycles are represented by Hecke cochains
of source cocycles whose difference is a boundary, then the targets are
cohomologous, with boundary carrier `T_p carrier`.
-/
theorem EichlerCohomologous_of_heckeCochainOp_eq_of_boundary_slash_commute
    (p : ℕ) (hp : 0 < p) (k : ℤ)
    {Ψ Φ ΨT ΦT : EichlerCocycle k} (carrier : ℍ → ℂ)
    (hΨT : ∀ γ : SL(2, ℤ), ΨT.c γ = heckeCochainOp p hp k Ψ γ)
    (hΦT : ∀ γ : SL(2, ℤ), ΦT.c γ = heckeCochainOp p hp k Φ γ)
    (hcarrier : Ψ - Φ = boundaryEichlerCocycle k carrier)
    (hcomm : ∀ γ : SL(2, ℤ),
      heckeOp p hp k (carrier ∣[2 - k] γ) =
        (heckeOp p hp k carrier) ∣[2 - k] γ) :
    EichlerCohomologous ΨT ΦT := by
  refine ⟨heckeOp p hp k carrier, ?_⟩
  ext γ τ
  have hdiff :=
    heckeCochainOp_difference_eq_boundary_heckeOp_of_slash_commute
      p hp k carrier hcarrier hcomm γ
  calc
    (ΨT - ΦT).c γ τ
        = (heckeCochainOp p hp k Ψ γ - heckeCochainOp p hp k Φ γ) τ := by
            rw [EichlerCocycle.sub_c, hΨT γ, hΦT γ]
    _ = (boundaryEichlerCocycle k (heckeOp p hp k carrier)).c γ τ := by
            exact congrFun hdiff τ

/--
A cocycle-level Hecke lift certificate for absolute Eichler cohomology.

This is the formal descent criterion: once an analytic construction provides
target cocycles matching `heckeCochainOp` and proves the boundary slash
compatibility interface, it automatically induces an additive endomorphism of
Eichler cohomology.
-/
structure EichlerHeckeLift (k : ℤ) (p : ℕ) (hp : 0 < p) where
  /-- The cocycle-level target selected by the analytic Hecke construction. -/
  mapCocycle : EichlerCocycle k →+ EichlerCocycle k
  /-- The selected target agrees with the raw coefficient-form Hecke cochain. -/
  hecke_cocycle :
    ∀ (Ψ : EichlerCocycle k) (γ : SL(2, ℤ)),
      (mapCocycle Ψ).c γ = heckeCochainOp p hp k Ψ γ
  /-- Boundaries are stable enough for the Hecke boundary calculation. -/
  boundary_compatible :
    ∀ Ψ Φ : EichlerCocycle k,
      BoundaryClassHeckeSlashCompatible p hp k Ψ Φ

namespace EichlerHeckeLift

variable {k : ℤ} {p : ℕ} {hp : 0 < p}

/-- An absolute Hecke lift sends cohomologous cocycles to cohomologous targets. -/
theorem map_cohomologous
    (H : EichlerHeckeLift k p hp)
    {Ψ Φ : EichlerCocycle k}
    (hcoh : EichlerCohomologous Ψ Φ) :
    EichlerCohomologous (H.mapCocycle Ψ) (H.mapCocycle Φ) := by
  rcases hcoh with ⟨carrier, hcarrier⟩
  exact EichlerCohomologous_of_heckeCochainOp_eq_of_boundary_slash_commute
    p hp k carrier (H.hecke_cocycle Ψ) (H.hecke_cocycle Φ)
      hcarrier (H.boundary_compatible Ψ Φ carrier hcarrier)

/-- Class-equality form of `map_cohomologous`. -/
theorem class_eq_of_cohomologous
    (H : EichlerHeckeLift k p hp)
    {Ψ Φ : EichlerCocycle k}
    (hcoh : EichlerCohomologous Ψ Φ) :
    EichlerCohomologyClass.of (H.mapCocycle Ψ) =
      EichlerCohomologyClass.of (H.mapCocycle Φ) :=
  EichlerCohomologyClass.of_eq_of_cohomologous (H.map_cohomologous hcoh)

/--
The descended additive endomorphism on Eichler cohomology induced by an
absolute Hecke lift certificate.
-/
noncomputable def liftClass
    (H : EichlerHeckeLift k p hp) :
    EichlerCohomologyClass k →+ EichlerCohomologyClass k where
  toFun := Quotient.lift
    (fun Ψ : EichlerCocycle k => EichlerCohomologyClass.of (H.mapCocycle Ψ))
    (fun Ψ Φ h => H.class_eq_of_cohomologous h)
  map_zero' := by
    change EichlerCohomologyClass.of (H.mapCocycle 0) =
      (0 : EichlerCohomologyClass k)
    rw [H.mapCocycle.map_zero]
    rfl
  map_add' := by
    intro x y
    refine Quotient.inductionOn₂ x y ?_
    intro Ψ Φ
    change EichlerCohomologyClass.of (H.mapCocycle (Ψ + Φ)) =
      EichlerCohomologyClass.of (H.mapCocycle Ψ) +
        EichlerCohomologyClass.of (H.mapCocycle Φ)
    rw [H.mapCocycle.map_add]
    rfl

@[simp]
theorem liftClass_of
    (H : EichlerHeckeLift k p hp) (Ψ : EichlerCocycle k) :
    H.liftClass (EichlerCohomologyClass.of Ψ) =
      EichlerCohomologyClass.of (H.mapCocycle Ψ) :=
  rfl

/--
If an absolute cohomology invariant intertwines the cocycle-level Hecke lift
with an additive observable operator, then the descended invariant intertwines
the quotient-level Hecke action with the same observable operator.
-/
theorem invariant_liftClass_intertwines
    {A : Type*} [AddCommGroup A]
    (H : EichlerHeckeLift k p hp)
    (I : EichlerCohomologyInvariant k A)
    (T : A →+ A)
    (hintertwine : ∀ Ψ : EichlerCocycle k,
      I.map (H.mapCocycle Ψ) = T (I.map Ψ))
    (x : EichlerCohomologyClass k) :
    I.lift (H.liftClass x) = T (I.lift x) := by
  refine Quotient.inductionOn x ?_
  intro Ψ
  exact hintertwine Ψ

/--
Finite-rollout form of `invariant_liftClass_intertwines`: an observable law
that holds for one Hecke step holds for every finite iterate.
-/
theorem invariant_liftClass_iterate_intertwines
    {A : Type*} [AddCommGroup A]
    (H : EichlerHeckeLift k p hp)
    (I : EichlerCohomologyInvariant k A)
    (T : A →+ A)
    (hintertwine : ∀ Ψ : EichlerCocycle k,
      I.map (H.mapCocycle Ψ) = T (I.map Ψ))
    (n : ℕ) (x : EichlerCohomologyClass k) :
    I.lift (addHomIterate H.liftClass n x) =
      addHomIterate T n (I.lift x) := by
  induction n generalizing x with
  | zero =>
      rfl
  | succ n ih =>
      calc
        I.lift (addHomIterate H.liftClass (n + 1) x)
            = I.lift (H.liftClass (addHomIterate H.liftClass n x)) := rfl
        _ = T (I.lift (addHomIterate H.liftClass n x)) :=
            H.invariant_liftClass_intertwines I T hintertwine
              (addHomIterate H.liftClass n x)
        _ = T (addHomIterate T n (I.lift x)) := by rw [ih x]
        _ = addHomIterate T (n + 1) (I.lift x) := rfl

/--
Observer indistinguishability is stable under every finite iterate of a
descended absolute Hecke lift.
-/
theorem invariant_liftClass_iterate_eq_of_lift_eq
    {A : Type*} [AddCommGroup A]
    (H : EichlerHeckeLift k p hp)
    (I : EichlerCohomologyInvariant k A)
    (T : A →+ A)
    (hintertwine : ∀ Ψ : EichlerCocycle k,
      I.map (H.mapCocycle Ψ) = T (I.map Ψ))
    (n : ℕ) {x y : EichlerCohomologyClass k}
    (hxy : I.lift x = I.lift y) :
    I.lift (addHomIterate H.liftClass n x) =
      I.lift (addHomIterate H.liftClass n y) := by
  calc
    I.lift (addHomIterate H.liftClass n x)
        = addHomIterate T n (I.lift x) :=
          H.invariant_liftClass_iterate_intertwines I T hintertwine n x
    _ = addHomIterate T n (I.lift y) := by rw [hxy]
    _ = I.lift (addHomIterate H.liftClass n y) := by
          exact (H.invariant_liftClass_iterate_intertwines I T hintertwine n y).symm

/--
The kernel of an absolute observable is stable under every finite iterate of
a descended Hecke lift.
-/
theorem invariant_liftClass_iterate_eq_zero_of_lift_eq_zero
    {A : Type*} [AddCommGroup A]
    (H : EichlerHeckeLift k p hp)
    (I : EichlerCohomologyInvariant k A)
    (T : A →+ A)
    (hintertwine : ∀ Ψ : EichlerCocycle k,
      I.map (H.mapCocycle Ψ) = T (I.map Ψ))
    (n : ℕ) {x : EichlerCohomologyClass k}
    (hx : I.lift x = 0) :
    I.lift (addHomIterate H.liftClass n x) = 0 := by
  calc
    I.lift (addHomIterate H.liftClass n x)
        = addHomIterate T n (I.lift x) :=
          H.invariant_liftClass_iterate_intertwines I T hintertwine n x
    _ = addHomIterate T n 0 := by rw [hx]
    _ = 0 := (addHomIterate T n).map_zero

/--
Observer indistinguishability is stable under a descended absolute Hecke lift:
if two classes have the same invariant value, their Hecke images have the same
invariant value whenever the invariant intertwines with an observable operator.
-/
theorem invariant_liftClass_eq_of_lift_eq
    {A : Type*} [AddCommGroup A]
    (H : EichlerHeckeLift k p hp)
    (I : EichlerCohomologyInvariant k A)
    (T : A →+ A)
    (hintertwine : ∀ Ψ : EichlerCocycle k,
      I.map (H.mapCocycle Ψ) = T (I.map Ψ))
    {x y : EichlerCohomologyClass k}
    (hxy : I.lift x = I.lift y) :
    I.lift (H.liftClass x) = I.lift (H.liftClass y) := by
  calc
    I.lift (H.liftClass x) = T (I.lift x) :=
      H.invariant_liftClass_intertwines I T hintertwine x
    _ = T (I.lift y) := by rw [hxy]
    _ = I.lift (H.liftClass y) := by
      exact (H.invariant_liftClass_intertwines I T hintertwine y).symm

/--
The kernel of an absolute observable is stable under the descended Hecke lift
whenever the observable intertwines with an additive operator.
-/
theorem invariant_liftClass_eq_zero_of_lift_eq_zero
    {A : Type*} [AddCommGroup A]
    (H : EichlerHeckeLift k p hp)
    (I : EichlerCohomologyInvariant k A)
    (T : A →+ A)
    (hintertwine : ∀ Ψ : EichlerCocycle k,
      I.map (H.mapCocycle Ψ) = T (I.map Ψ))
    {x : EichlerCohomologyClass k}
    (hx : I.lift x = 0) :
    I.lift (H.liftClass x) = 0 := by
  calc
    I.lift (H.liftClass x) = T (I.lift x) :=
      H.invariant_liftClass_intertwines I T hintertwine x
    _ = T 0 := by rw [hx]
    _ = 0 := T.map_zero

/--
Fixed absolute observable values remain fixed after descending the Hecke lift
to cohomology.
-/
theorem invariant_liftClass_fixed
    {A : Type*} [AddCommGroup A]
    (H : EichlerHeckeLift k p hp)
    (I : EichlerCohomologyInvariant k A)
    (hfixed : ∀ Ψ : EichlerCocycle k,
      I.map (H.mapCocycle Ψ) = I.map Ψ)
    (x : EichlerCohomologyClass k) :
    I.lift (H.liftClass x) = I.lift x := by
  refine Quotient.inductionOn x ?_
  intro Ψ
  exact hfixed Ψ

/--
Fixed absolute observable values remain fixed under every finite iterate of
the descended Hecke lift.
-/
theorem invariant_liftClass_iterate_fixed
    {A : Type*} [AddCommGroup A]
    (H : EichlerHeckeLift k p hp)
    (I : EichlerCohomologyInvariant k A)
    (hfixed : ∀ Ψ : EichlerCocycle k,
      I.map (H.mapCocycle Ψ) = I.map Ψ)
    (n : ℕ) (x : EichlerCohomologyClass k) :
    I.lift (addHomIterate H.liftClass n x) = I.lift x := by
  induction n generalizing x with
  | zero =>
      rfl
  | succ n ih =>
      calc
        I.lift (addHomIterate H.liftClass (n + 1) x)
            = I.lift (H.liftClass (addHomIterate H.liftClass n x)) := rfl
        _ = I.lift (addHomIterate H.liftClass n x) :=
            H.invariant_liftClass_fixed I hfixed (addHomIterate H.liftClass n x)
        _ = I.lift x := ih x

/--
Integer-eigenvalue absolute observable values survive quotient descent of the
Hecke lift.
-/
theorem invariant_liftClass_zsmul
    {A : Type*} [AddCommGroup A]
    (H : EichlerHeckeLift k p hp)
    (I : EichlerCohomologyInvariant k A)
    (n : ℤ)
    (heigen : ∀ Ψ : EichlerCocycle k,
      I.map (H.mapCocycle Ψ) = n • I.map Ψ)
    (x : EichlerCohomologyClass k) :
    I.lift (H.liftClass x) = n • I.lift x := by
  refine Quotient.inductionOn x ?_
  intro Ψ
  exact heigen Ψ

/--
Finite-rollout form for integer-eigenvalue absolute readouts: every Hecke
iterate is observed by the corresponding iterate of scalar multiplication.
-/
theorem invariant_liftClass_iterate_zsmul
    {A : Type*} [AddCommGroup A]
    (H : EichlerHeckeLift k p hp)
    (I : EichlerCohomologyInvariant k A)
    (n : ℤ)
    (heigen : ∀ Ψ : EichlerCocycle k,
      I.map (H.mapCocycle Ψ) = n • I.map Ψ)
    (m : ℕ) (x : EichlerCohomologyClass k) :
    I.lift (addHomIterate H.liftClass m x) =
      addHomIterate (zsmulAddHom n) m (I.lift x) :=
  H.invariant_liftClass_iterate_intertwines I (zsmulAddHom n) heigen m x

/--
Integer-eigenvalue observable indistinguishability is stable under a descended
absolute Hecke lift.
-/
theorem invariant_liftClass_zsmul_eq_of_lift_eq
    {A : Type*} [AddCommGroup A]
    (H : EichlerHeckeLift k p hp)
    (I : EichlerCohomologyInvariant k A)
    (n : ℤ)
    (heigen : ∀ Ψ : EichlerCocycle k,
      I.map (H.mapCocycle Ψ) = n • I.map Ψ)
    {x y : EichlerCohomologyClass k}
    (hxy : I.lift x = I.lift y) :
    I.lift (H.liftClass x) = I.lift (H.liftClass y) := by
  calc
    I.lift (H.liftClass x) = n • I.lift x :=
      H.invariant_liftClass_zsmul I n heigen x
    _ = n • I.lift y := by rw [hxy]
    _ = I.lift (H.liftClass y) := by
      exact (H.invariant_liftClass_zsmul I n heigen y).symm

/--
The kernel of an integer-eigenvalue absolute observable is stable under a
descended Hecke lift.
-/
theorem invariant_liftClass_zsmul_eq_zero_of_lift_eq_zero
    {A : Type*} [AddCommGroup A]
    (H : EichlerHeckeLift k p hp)
    (I : EichlerCohomologyInvariant k A)
    (n : ℤ)
    (heigen : ∀ Ψ : EichlerCocycle k,
      I.map (H.mapCocycle Ψ) = n • I.map Ψ)
    {x : EichlerCohomologyClass k}
    (hx : I.lift x = 0) :
    I.lift (H.liftClass x) = 0 := by
  calc
    I.lift (H.liftClass x) = n • I.lift x :=
      H.invariant_liftClass_zsmul I n heigen x
    _ = n • (0 : A) := by rw [hx]
    _ = 0 := by simp

end EichlerHeckeLift

/--
Relative quotient-level form: if two target cocycles are represented by Hecke
cochains of source cocycles whose difference is an allowed boundary, then the
targets are relatively cohomologous whenever the Hecke-transformed carrier is
also allowed.
-/
theorem RelativeEichlerCohomologous_of_heckeCochainOp_eq_of_allowed_boundary
    {k : ℤ} (B : EichlerBoundaryCondition k)
    (p : ℕ) (hp : 0 < p)
    {Ψ Φ ΨT ΦT : EichlerCocycle k} (carrier : ℍ → ℂ)
    (hΨT : ∀ γ : SL(2, ℤ), ΨT.c γ = heckeCochainOp p hp k Ψ γ)
    (hΦT : ∀ γ : SL(2, ℤ), ΦT.c γ = heckeCochainOp p hp k Φ γ)
    (hcarrier : Ψ - Φ = boundaryEichlerCocycle k carrier)
    (hallowedT : B.allowed (heckeOp p hp k carrier))
    (hcomm : BoundaryCarrierHeckeSlashCompatible p hp k carrier) :
    RelativeEichlerCohomologous B ΨT ΦT := by
  refine ⟨heckeOp p hp k carrier, hallowedT, ?_⟩
  ext γ τ
  have hdiff :=
    heckeCochainOp_difference_eq_boundary_heckeOp_of_slash_commute
      p hp k carrier hcarrier hcomm γ
  calc
    (ΨT - ΦT).c γ τ
        = (heckeCochainOp p hp k Ψ γ - heckeCochainOp p hp k Φ γ) τ := by
            rw [EichlerCocycle.sub_c, hΨT γ, hΦT γ]
    _ = (boundaryEichlerCocycle k (heckeOp p hp k carrier)).c γ τ := by
            exact congrFun hdiff τ

/--
A cocycle-level Hecke lift certificate for the relative quotient.

The analytic hard part is packaged in two fields:
* `hecke_cocycle`: the chosen target cocycle really represents the raw Hecke
  cochain formula;
* `boundary_compatible`: allowed source-boundary carriers remain allowed after
  `T_p` and satisfy the slash-commutation interface needed by the boundary
  calculation.

Given such a certificate, `liftClass` below constructs an additive endomorphism
of relative Eichler cohomology.
-/
structure RelativeEichlerHeckeLift
    {k : ℤ} (B : EichlerBoundaryCondition k) (p : ℕ) (hp : 0 < p) where
  /-- The cocycle-level target selected by the analytic Hecke construction. -/
  mapCocycle : EichlerCocycle k →+ EichlerCocycle k
  /-- The selected target agrees with the raw coefficient-form Hecke cochain. -/
  hecke_cocycle :
    ∀ (Ψ : EichlerCocycle k) (γ : SL(2, ℤ)),
      (mapCocycle Ψ).c γ = heckeCochainOp p hp k Ψ γ
  /-- Allowed boundaries are stable enough for the Hecke boundary calculation. -/
  boundary_compatible :
    ∀ Ψ Φ : EichlerCocycle k,
      RelativeBoundaryClassHeckeCompatible B p hp Ψ Φ

namespace RelativeEichlerHeckeLift

variable {k : ℤ} {B : EichlerBoundaryCondition k} {p : ℕ} {hp : 0 < p}

/--
A relative Hecke lift sends relatively cohomologous cocycles to relatively
cohomologous targets.
-/
theorem map_relative
    (H : RelativeEichlerHeckeLift B p hp)
    {Ψ Φ : EichlerCocycle k}
    (hrel : RelativeEichlerCohomologous B Ψ Φ) :
    RelativeEichlerCohomologous B (H.mapCocycle Ψ) (H.mapCocycle Φ) := by
  rcases hrel with ⟨carrier, hallowed, hcarrier⟩
  rcases H.boundary_compatible Ψ Φ carrier hallowed hcarrier with ⟨hallowedT, hcomm⟩
  exact RelativeEichlerCohomologous_of_heckeCochainOp_eq_of_allowed_boundary
    B p hp carrier (H.hecke_cocycle Ψ) (H.hecke_cocycle Φ)
      hcarrier hallowedT hcomm

/-- Class-equality form of `map_relative`. -/
theorem class_eq_of_relative
    (H : RelativeEichlerHeckeLift B p hp)
    {Ψ Φ : EichlerCocycle k}
    (hrel : RelativeEichlerCohomologous B Ψ Φ) :
    RelativeEichlerCohomologyClass.of (B := B) (H.mapCocycle Ψ) =
      RelativeEichlerCohomologyClass.of (B := B) (H.mapCocycle Φ) :=
  RelativeEichlerCohomologyClass.of_eq_of_relative (H.map_relative hrel)

/--
The descended additive endomorphism on relative Eichler cohomology induced by
a relative Hecke lift certificate.
-/
noncomputable def liftClass
    (H : RelativeEichlerHeckeLift B p hp) :
    RelativeEichlerCohomologyClass B →+ RelativeEichlerCohomologyClass B where
  toFun := Quotient.lift
    (fun Ψ : EichlerCocycle k =>
      RelativeEichlerCohomologyClass.of (B := B) (H.mapCocycle Ψ))
    (fun Ψ Φ h => H.class_eq_of_relative h)
  map_zero' := by
    change RelativeEichlerCohomologyClass.of (B := B) (H.mapCocycle 0) =
      (0 : RelativeEichlerCohomologyClass B)
    rw [H.mapCocycle.map_zero]
    rfl
  map_add' := by
    intro x y
    refine Quotient.inductionOn₂ x y ?_
    intro Ψ Φ
    change RelativeEichlerCohomologyClass.of (B := B) (H.mapCocycle (Ψ + Φ)) =
      RelativeEichlerCohomologyClass.of (B := B) (H.mapCocycle Ψ) +
        RelativeEichlerCohomologyClass.of (B := B) (H.mapCocycle Φ)
    rw [H.mapCocycle.map_add]
    rfl

@[simp]
theorem liftClass_of
    (H : RelativeEichlerHeckeLift B p hp) (Ψ : EichlerCocycle k) :
    H.liftClass (RelativeEichlerCohomologyClass.of (B := B) Ψ) =
      RelativeEichlerCohomologyClass.of (B := B) (H.mapCocycle Ψ) :=
  rfl

/--
If a relative invariant intertwines the cocycle-level Hecke lift with an
additive observable operator, then its descended invariant intertwines the
quotient-level Hecke action with that same observable operator.
-/
theorem invariant_liftClass_intertwines
    {A : Type*} [AddCommGroup A]
    (H : RelativeEichlerHeckeLift B p hp)
    (I : RelativeEichlerCohomologyInvariant B A)
    (T : A →+ A)
    (hintertwine : ∀ Ψ : EichlerCocycle k,
      I.map (H.mapCocycle Ψ) = T (I.map Ψ))
    (x : RelativeEichlerCohomologyClass B) :
    I.lift (H.liftClass x) = T (I.lift x) := by
  refine Quotient.inductionOn x ?_
  intro Ψ
  exact hintertwine Ψ

/--
Finite-rollout form of `invariant_liftClass_intertwines`: a relative
observable law that holds for one Hecke step holds for every finite iterate.
-/
theorem invariant_liftClass_iterate_intertwines
    {A : Type*} [AddCommGroup A]
    (H : RelativeEichlerHeckeLift B p hp)
    (I : RelativeEichlerCohomologyInvariant B A)
    (T : A →+ A)
    (hintertwine : ∀ Ψ : EichlerCocycle k,
      I.map (H.mapCocycle Ψ) = T (I.map Ψ))
    (n : ℕ) (x : RelativeEichlerCohomologyClass B) :
    I.lift (addHomIterate H.liftClass n x) =
      addHomIterate T n (I.lift x) := by
  induction n generalizing x with
  | zero =>
      rfl
  | succ n ih =>
      calc
        I.lift (addHomIterate H.liftClass (n + 1) x)
            = I.lift (H.liftClass (addHomIterate H.liftClass n x)) := rfl
        _ = T (I.lift (addHomIterate H.liftClass n x)) :=
            H.invariant_liftClass_intertwines I T hintertwine
              (addHomIterate H.liftClass n x)
        _ = T (addHomIterate T n (I.lift x)) := by rw [ih x]
        _ = addHomIterate T (n + 1) (I.lift x) := rfl

/--
Relative observer indistinguishability is stable under every finite iterate
of a descended Hecke lift.
-/
theorem invariant_liftClass_iterate_eq_of_lift_eq
    {A : Type*} [AddCommGroup A]
    (H : RelativeEichlerHeckeLift B p hp)
    (I : RelativeEichlerCohomologyInvariant B A)
    (T : A →+ A)
    (hintertwine : ∀ Ψ : EichlerCocycle k,
      I.map (H.mapCocycle Ψ) = T (I.map Ψ))
    (n : ℕ) {x y : RelativeEichlerCohomologyClass B}
    (hxy : I.lift x = I.lift y) :
    I.lift (addHomIterate H.liftClass n x) =
      I.lift (addHomIterate H.liftClass n y) := by
  calc
    I.lift (addHomIterate H.liftClass n x)
        = addHomIterate T n (I.lift x) :=
          H.invariant_liftClass_iterate_intertwines I T hintertwine n x
    _ = addHomIterate T n (I.lift y) := by rw [hxy]
    _ = I.lift (addHomIterate H.liftClass n y) := by
          exact (H.invariant_liftClass_iterate_intertwines I T hintertwine n y).symm

/--
The kernel of a relative observable is stable under every finite iterate of a
descended Hecke lift.
-/
theorem invariant_liftClass_iterate_eq_zero_of_lift_eq_zero
    {A : Type*} [AddCommGroup A]
    (H : RelativeEichlerHeckeLift B p hp)
    (I : RelativeEichlerCohomologyInvariant B A)
    (T : A →+ A)
    (hintertwine : ∀ Ψ : EichlerCocycle k,
      I.map (H.mapCocycle Ψ) = T (I.map Ψ))
    (n : ℕ) {x : RelativeEichlerCohomologyClass B}
    (hx : I.lift x = 0) :
    I.lift (addHomIterate H.liftClass n x) = 0 := by
  calc
    I.lift (addHomIterate H.liftClass n x)
        = addHomIterate T n (I.lift x) :=
          H.invariant_liftClass_iterate_intertwines I T hintertwine n x
    _ = addHomIterate T n 0 := by rw [hx]
    _ = 0 := (addHomIterate T n).map_zero

/--
Observer indistinguishability is stable under a descended relative Hecke lift:
if two relative classes have the same invariant value, their Hecke images have
the same invariant value whenever the invariant intertwines with an observable
operator.
-/
theorem invariant_liftClass_eq_of_lift_eq
    {A : Type*} [AddCommGroup A]
    (H : RelativeEichlerHeckeLift B p hp)
    (I : RelativeEichlerCohomologyInvariant B A)
    (T : A →+ A)
    (hintertwine : ∀ Ψ : EichlerCocycle k,
      I.map (H.mapCocycle Ψ) = T (I.map Ψ))
    {x y : RelativeEichlerCohomologyClass B}
    (hxy : I.lift x = I.lift y) :
    I.lift (H.liftClass x) = I.lift (H.liftClass y) := by
  calc
    I.lift (H.liftClass x) = T (I.lift x) :=
      H.invariant_liftClass_intertwines I T hintertwine x
    _ = T (I.lift y) := by rw [hxy]
    _ = I.lift (H.liftClass y) := by
      exact (H.invariant_liftClass_intertwines I T hintertwine y).symm

/--
The kernel of a relative observable is stable under the descended Hecke lift
whenever the observable intertwines with an additive operator.
-/
theorem invariant_liftClass_eq_zero_of_lift_eq_zero
    {A : Type*} [AddCommGroup A]
    (H : RelativeEichlerHeckeLift B p hp)
    (I : RelativeEichlerCohomologyInvariant B A)
    (T : A →+ A)
    (hintertwine : ∀ Ψ : EichlerCocycle k,
      I.map (H.mapCocycle Ψ) = T (I.map Ψ))
    {x : RelativeEichlerCohomologyClass B}
    (hx : I.lift x = 0) :
    I.lift (H.liftClass x) = 0 := by
  calc
    I.lift (H.liftClass x) = T (I.lift x) :=
      H.invariant_liftClass_intertwines I T hintertwine x
    _ = T 0 := by rw [hx]
    _ = 0 := T.map_zero

/--
Fixed relative observable values remain fixed after descending the Hecke lift
to the relative quotient.
-/
theorem invariant_liftClass_fixed
    {A : Type*} [AddCommGroup A]
    (H : RelativeEichlerHeckeLift B p hp)
    (I : RelativeEichlerCohomologyInvariant B A)
    (hfixed : ∀ Ψ : EichlerCocycle k,
      I.map (H.mapCocycle Ψ) = I.map Ψ)
    (x : RelativeEichlerCohomologyClass B) :
    I.lift (H.liftClass x) = I.lift x := by
  refine Quotient.inductionOn x ?_
  intro Ψ
  exact hfixed Ψ

/--
Fixed relative observable values remain fixed under every finite iterate of
the descended Hecke lift.
-/
theorem invariant_liftClass_iterate_fixed
    {A : Type*} [AddCommGroup A]
    (H : RelativeEichlerHeckeLift B p hp)
    (I : RelativeEichlerCohomologyInvariant B A)
    (hfixed : ∀ Ψ : EichlerCocycle k,
      I.map (H.mapCocycle Ψ) = I.map Ψ)
    (n : ℕ) (x : RelativeEichlerCohomologyClass B) :
    I.lift (addHomIterate H.liftClass n x) = I.lift x := by
  induction n generalizing x with
  | zero =>
      rfl
  | succ n ih =>
      calc
        I.lift (addHomIterate H.liftClass (n + 1) x)
            = I.lift (H.liftClass (addHomIterate H.liftClass n x)) := rfl
        _ = I.lift (addHomIterate H.liftClass n x) :=
            H.invariant_liftClass_fixed I hfixed (addHomIterate H.liftClass n x)
        _ = I.lift x := ih x

/--
Integer-eigenvalue relative observable values survive quotient descent of the
Hecke lift.
-/
theorem invariant_liftClass_zsmul
    {A : Type*} [AddCommGroup A]
    (H : RelativeEichlerHeckeLift B p hp)
    (I : RelativeEichlerCohomologyInvariant B A)
    (n : ℤ)
    (heigen : ∀ Ψ : EichlerCocycle k,
      I.map (H.mapCocycle Ψ) = n • I.map Ψ)
    (x : RelativeEichlerCohomologyClass B) :
    I.lift (H.liftClass x) = n • I.lift x := by
  refine Quotient.inductionOn x ?_
  intro Ψ
  exact heigen Ψ

/--
Finite-rollout form for integer-eigenvalue relative readouts: every Hecke
iterate is observed by the corresponding iterate of scalar multiplication.
-/
theorem invariant_liftClass_iterate_zsmul
    {A : Type*} [AddCommGroup A]
    (H : RelativeEichlerHeckeLift B p hp)
    (I : RelativeEichlerCohomologyInvariant B A)
    (n : ℤ)
    (heigen : ∀ Ψ : EichlerCocycle k,
      I.map (H.mapCocycle Ψ) = n • I.map Ψ)
    (m : ℕ) (x : RelativeEichlerCohomologyClass B) :
    I.lift (addHomIterate H.liftClass m x) =
      addHomIterate (zsmulAddHom n) m (I.lift x) :=
  H.invariant_liftClass_iterate_intertwines I (zsmulAddHom n) heigen m x

/--
Integer-eigenvalue observable indistinguishability is stable under a descended
relative Hecke lift.
-/
theorem invariant_liftClass_zsmul_eq_of_lift_eq
    {A : Type*} [AddCommGroup A]
    (H : RelativeEichlerHeckeLift B p hp)
    (I : RelativeEichlerCohomologyInvariant B A)
    (n : ℤ)
    (heigen : ∀ Ψ : EichlerCocycle k,
      I.map (H.mapCocycle Ψ) = n • I.map Ψ)
    {x y : RelativeEichlerCohomologyClass B}
    (hxy : I.lift x = I.lift y) :
    I.lift (H.liftClass x) = I.lift (H.liftClass y) := by
  calc
    I.lift (H.liftClass x) = n • I.lift x :=
      H.invariant_liftClass_zsmul I n heigen x
    _ = n • I.lift y := by rw [hxy]
    _ = I.lift (H.liftClass y) := by
      exact (H.invariant_liftClass_zsmul I n heigen y).symm

/--
The kernel of an integer-eigenvalue relative observable is stable under a
descended Hecke lift.
-/
theorem invariant_liftClass_zsmul_eq_zero_of_lift_eq_zero
    {A : Type*} [AddCommGroup A]
    (H : RelativeEichlerHeckeLift B p hp)
    (I : RelativeEichlerCohomologyInvariant B A)
    (n : ℤ)
    (heigen : ∀ Ψ : EichlerCocycle k,
      I.map (H.mapCocycle Ψ) = n • I.map Ψ)
    {x : RelativeEichlerCohomologyClass B}
    (hx : I.lift x = 0) :
    I.lift (H.liftClass x) = 0 := by
  calc
    I.lift (H.liftClass x) = n • I.lift x :=
      H.invariant_liftClass_zsmul I n heigen x
    _ = n • (0 : A) := by rw [hx]
    _ = 0 := by simp

/--
For the finest relative quotient, a descended relative Hecke lift is exactly
its raw cocycle-level map under `zeroOnlyAddEquivCocycle`.
-/
theorem zeroOnlyAddEquivCocycle_liftClass
    (H : RelativeEichlerHeckeLift (EichlerBoundaryCondition.zeroOnly k) p hp)
    (x : RelativeEichlerCohomologyClass (EichlerBoundaryCondition.zeroOnly k)) :
    RelativeEichlerCohomologyClass.zeroOnlyAddEquivCocycle k (H.liftClass x) =
      H.mapCocycle
        (RelativeEichlerCohomologyClass.zeroOnlyAddEquivCocycle k x) := by
  refine Quotient.inductionOn x ?_
  intro Ψ
  rfl

/--
Inverse form of `zeroOnlyAddEquivCocycle_liftClass`: transporting a raw
cocycle into the finest quotient and then applying the descended lift agrees
with first applying the cocycle-level map.
-/
theorem liftClass_ofZeroOnly
    (H : RelativeEichlerHeckeLift (EichlerBoundaryCondition.zeroOnly k) p hp)
    (Ψ : EichlerCocycle k) :
    H.liftClass (RelativeEichlerCohomologyClass.ofZeroOnly k Ψ) =
      RelativeEichlerCohomologyClass.ofZeroOnly k (H.mapCocycle Ψ) :=
  rfl

/--
Combine compatible relative Hecke lift certificates on two boundary
conditions into one certificate on their meet.
-/
def onInf
    {B₁ B₂ : EichlerBoundaryCondition k}
    (H₁ : RelativeEichlerHeckeLift B₁ p hp)
    (H₂ : RelativeEichlerHeckeLift B₂ p hp)
    (_hmap : H₁.mapCocycle = H₂.mapCocycle) :
    RelativeEichlerHeckeLift (EichlerBoundaryCondition.inf B₁ B₂) p hp where
  mapCocycle := H₁.mapCocycle
  hecke_cocycle := H₁.hecke_cocycle
  boundary_compatible := by
    intro Ψ Φ carrier hallowed hcarrier
    rcases H₁.boundary_compatible Ψ Φ carrier hallowed.1 hcarrier with
      ⟨hallowedT₁, hcomm₁⟩
    rcases H₂.boundary_compatible Ψ Φ carrier hallowed.2 hcarrier with
      ⟨hallowedT₂, _hcomm₂⟩
    exact ⟨⟨hallowedT₁, hallowedT₂⟩, hcomm₁⟩

@[simp]
theorem onInf_mapCocycle
    {B₁ B₂ : EichlerBoundaryCondition k}
    (H₁ : RelativeEichlerHeckeLift B₁ p hp)
    (H₂ : RelativeEichlerHeckeLift B₂ p hp)
    (hmap : H₁.mapCocycle = H₂.mapCocycle) :
    (H₁.onInf H₂ hmap).mapCocycle = H₁.mapCocycle :=
  rfl

/--
Combine compatible relative Hecke lift certificates on two boundary
conditions into one certificate on their join.
-/
def onSup
    {B₁ B₂ : EichlerBoundaryCondition k}
    (H₁ : RelativeEichlerHeckeLift B₁ p hp)
    (H₂ : RelativeEichlerHeckeLift B₂ p hp)
    (_hmap : H₁.mapCocycle = H₂.mapCocycle) :
    RelativeEichlerHeckeLift (EichlerBoundaryCondition.sup B₁ B₂) p hp where
  mapCocycle := H₁.mapCocycle
  hecke_cocycle := H₁.hecke_cocycle
  boundary_compatible := by
    intro Ψ Φ carrier hallowed hcarrier
    rcases hallowed with ⟨F₁, F₂, hF₁, hF₂, hcarrier_sum⟩
    let Χ : EichlerCocycle k := Φ + boundaryEichlerCocycle k F₂
    have hsplit : Ψ - Φ =
        boundaryEichlerCocycle k F₁ + boundaryEichlerCocycle k F₂ := by
      rw [hcarrier_sum, boundaryEichlerCocycle_add] at hcarrier
      exact hcarrier
    have hcarrier₁ : Ψ - Χ = boundaryEichlerCocycle k F₁ := by
      ext γ τ
      have hpoint :
          Ψ.c γ τ - Φ.c γ τ =
            (boundaryEichlerCocycle k F₁).c γ τ +
              (boundaryEichlerCocycle k F₂).c γ τ := by
        have hraw :=
          congrFun (congrArg (fun C : EichlerCocycle k => C.c γ) hsplit) τ
        simpa only [EichlerCocycle.sub_c, EichlerCocycle.add_c, Pi.sub_apply,
          Pi.add_apply] using hraw
      change
        Ψ.c γ τ - (Φ.c γ τ + (boundaryEichlerCocycle k F₂).c γ τ) =
          (boundaryEichlerCocycle k F₁).c γ τ
      calc
        Ψ.c γ τ - (Φ.c γ τ + (boundaryEichlerCocycle k F₂).c γ τ)
            = (Ψ.c γ τ - Φ.c γ τ) -
                (boundaryEichlerCocycle k F₂).c γ τ := by ring
        _ = ((boundaryEichlerCocycle k F₁).c γ τ +
                (boundaryEichlerCocycle k F₂).c γ τ) -
              (boundaryEichlerCocycle k F₂).c γ τ := by rw [hpoint]
        _ = (boundaryEichlerCocycle k F₁).c γ τ := by ring
    have hcarrier₂ : Χ - Φ = boundaryEichlerCocycle k F₂ := by
      ext γ τ
      simp only [Χ, EichlerCocycle.sub_c, EichlerCocycle.add_c, Pi.sub_apply,
        Pi.add_apply]
      abel
    rcases H₁.boundary_compatible Ψ Χ F₁ hF₁ hcarrier₁ with
      ⟨hallowedT₁, hcomm₁⟩
    rcases H₂.boundary_compatible Χ Φ F₂ hF₂ hcarrier₂ with
      ⟨hallowedT₂, hcomm₂⟩
    refine ⟨?_, ?_⟩
    · refine ⟨heckeOp p hp k F₁, heckeOp p hp k F₂,
        hallowedT₁, hallowedT₂, ?_⟩
      rw [hcarrier_sum, heckeOp_add]
    · rw [hcarrier_sum]
      exact BoundaryCarrierHeckeSlashCompatible.add p hp k hcomm₁ hcomm₂

@[simp]
theorem onSup_mapCocycle
    {B₁ B₂ : EichlerBoundaryCondition k}
    (H₁ : RelativeEichlerHeckeLift B₁ p hp)
    (H₂ : RelativeEichlerHeckeLift B₂ p hp)
    (hmap : H₁.mapCocycle = H₂.mapCocycle) :
    (H₁.onSup H₂ hmap).mapCocycle = H₁.mapCocycle :=
  rfl

/--
The meet Hecke lift commutes with projection to the product of the two
component relative quotients.
-/
theorem infToProduct_liftClass_onInf
    {B₁ B₂ : EichlerBoundaryCondition k}
    (H₁ : RelativeEichlerHeckeLift B₁ p hp)
    (H₂ : RelativeEichlerHeckeLift B₂ p hp)
    (hmap : H₁.mapCocycle = H₂.mapCocycle)
    (x : RelativeEichlerCohomologyClass (EichlerBoundaryCondition.inf B₁ B₂)) :
    RelativeEichlerCohomologyClass.infToProduct B₁ B₂
        ((H₁.onInf H₂ hmap).liftClass x) =
      (H₁.liftClass
          (RelativeEichlerCohomologyClass.mapOfRefines
            (EichlerBoundaryCondition.inf_refines_left B₁ B₂) x),
        H₂.liftClass
          (RelativeEichlerCohomologyClass.mapOfRefines
            (EichlerBoundaryCondition.inf_refines_right B₁ B₂) x)) := by
  refine Quotient.inductionOn x ?_
  intro Ψ
  change
    (RelativeEichlerCohomologyClass.of (B := B₁) (H₁.mapCocycle Ψ),
      RelativeEichlerCohomologyClass.of (B := B₂) (H₁.mapCocycle Ψ)) =
    (RelativeEichlerCohomologyClass.of (B := B₁) (H₁.mapCocycle Ψ),
      RelativeEichlerCohomologyClass.of (B := B₂) (H₂.mapCocycle Ψ))
  rw [hmap]

/--
The join Hecke lift commutes with quotient fusion.
-/
theorem productToSup_liftClass_onSup
    {B₁ B₂ : EichlerBoundaryCondition k}
    (H₁ : RelativeEichlerHeckeLift B₁ p hp)
    (H₂ : RelativeEichlerHeckeLift B₂ p hp)
    (hmap : H₁.mapCocycle = H₂.mapCocycle)
    (x : RelativeEichlerCohomologyClass B₁ × RelativeEichlerCohomologyClass B₂) :
    (H₁.onSup H₂ hmap).liftClass
        (RelativeEichlerCohomologyClass.productToSup B₁ B₂ x) =
      RelativeEichlerCohomologyClass.productToSup B₁ B₂
        (H₁.liftClass x.1, H₂.liftClass x.2) := by
  rcases x with ⟨x₁, x₂⟩
  refine Quotient.inductionOn x₁ ?_
  intro Ψ
  refine Quotient.inductionOn x₂ ?_
  intro Φ
  change
    RelativeEichlerCohomologyClass.of
        (B := EichlerBoundaryCondition.sup B₁ B₂)
        (H₁.mapCocycle (Ψ + Φ)) =
      RelativeEichlerCohomologyClass.of
        (B := EichlerBoundaryCondition.sup B₁ B₂)
        (H₁.mapCocycle Ψ + H₂.mapCocycle Φ)
  rw [H₁.mapCocycle.map_add, hmap]

/--
Paired meet readouts commute with the combined meet Hecke lift.
-/
theorem pairOnInf_lift_liftClass_onInf
    {B₁ B₂ : EichlerBoundaryCondition k}
    {A₁ A₂ : Type*} [AddCommGroup A₁] [AddCommGroup A₂]
    (H₁ : RelativeEichlerHeckeLift B₁ p hp)
    (H₂ : RelativeEichlerHeckeLift B₂ p hp)
    (hmap : H₁.mapCocycle = H₂.mapCocycle)
    (I₁ : RelativeEichlerCohomologyInvariant B₁ A₁)
    (I₂ : RelativeEichlerCohomologyInvariant B₂ A₂)
    (x : RelativeEichlerCohomologyClass (EichlerBoundaryCondition.inf B₁ B₂)) :
    (I₁.pairOnInf I₂).lift ((H₁.onInf H₂ hmap).liftClass x) =
      (I₁.lift
          (H₁.liftClass
            (RelativeEichlerCohomologyClass.mapOfRefines
              (EichlerBoundaryCondition.inf_refines_left B₁ B₂) x)),
        I₂.lift
          (H₂.liftClass
            (RelativeEichlerCohomologyClass.mapOfRefines
              (EichlerBoundaryCondition.inf_refines_right B₁ B₂) x))) := by
  refine Quotient.inductionOn x ?_
  intro Ψ
  change
    (I₁.map (H₁.mapCocycle Ψ), I₂.map (H₁.mapCocycle Ψ)) =
      (I₁.map (H₁.mapCocycle Ψ), I₂.map (H₂.mapCocycle Ψ))
  rw [hmap]

/--
If the component meet readouts intertwine their component Hecke lifts with
observable operators, the paired meet readout evolves componentwise.
-/
theorem pairOnInf_liftClass_onInf_intertwines
    {B₁ B₂ : EichlerBoundaryCondition k}
    {A₁ A₂ : Type*} [AddCommGroup A₁] [AddCommGroup A₂]
    (H₁ : RelativeEichlerHeckeLift B₁ p hp)
    (H₂ : RelativeEichlerHeckeLift B₂ p hp)
    (hmap : H₁.mapCocycle = H₂.mapCocycle)
    (I₁ : RelativeEichlerCohomologyInvariant B₁ A₁)
    (I₂ : RelativeEichlerCohomologyInvariant B₂ A₂)
    (T₁ : A₁ →+ A₁) (T₂ : A₂ →+ A₂)
    (hintertwine₁ : ∀ Ψ : EichlerCocycle k,
      I₁.map (H₁.mapCocycle Ψ) = T₁ (I₁.map Ψ))
    (hintertwine₂ : ∀ Ψ : EichlerCocycle k,
      I₂.map (H₂.mapCocycle Ψ) = T₂ (I₂.map Ψ))
    (x : RelativeEichlerCohomologyClass (EichlerBoundaryCondition.inf B₁ B₂)) :
    (I₁.pairOnInf I₂).lift ((H₁.onInf H₂ hmap).liftClass x) =
      (T₁ ((I₁.pairOnInf I₂).lift x).1,
        T₂ ((I₁.pairOnInf I₂).lift x).2) := by
  refine Quotient.inductionOn x ?_
  intro Ψ
  change
    (I₁.map (H₁.mapCocycle Ψ), I₂.map (H₁.mapCocycle Ψ)) =
      (T₁ (I₁.map Ψ), T₂ (I₂.map Ψ))
  ext
  · exact hintertwine₁ Ψ
  · have hΨ : H₁.mapCocycle Ψ = H₂.mapCocycle Ψ := by
      rw [hmap]
    rw [hΨ]
    exact hintertwine₂ Ψ

/--
If both component meet readouts have the same integer Hecke eigenvalue, the
paired meet readout has that eigenvalue for the combined meet Hecke lift.
-/
theorem pairOnInf_liftClass_onInf_zsmul
    {B₁ B₂ : EichlerBoundaryCondition k}
    {A₁ A₂ : Type*} [AddCommGroup A₁] [AddCommGroup A₂]
    (H₁ : RelativeEichlerHeckeLift B₁ p hp)
    (H₂ : RelativeEichlerHeckeLift B₂ p hp)
    (hmap : H₁.mapCocycle = H₂.mapCocycle)
    (I₁ : RelativeEichlerCohomologyInvariant B₁ A₁)
    (I₂ : RelativeEichlerCohomologyInvariant B₂ A₂)
    (n : ℤ)
    (heigen₁ : ∀ Ψ : EichlerCocycle k,
      I₁.map (H₁.mapCocycle Ψ) = n • I₁.map Ψ)
    (heigen₂ : ∀ Ψ : EichlerCocycle k,
      I₂.map (H₂.mapCocycle Ψ) = n • I₂.map Ψ)
    (x : RelativeEichlerCohomologyClass (EichlerBoundaryCondition.inf B₁ B₂)) :
    (I₁.pairOnInf I₂).lift ((H₁.onInf H₂ hmap).liftClass x) =
      n • (I₁.pairOnInf I₂).lift x := by
  refine Quotient.inductionOn x ?_
  intro Ψ
  change
    (I₁.map (H₁.mapCocycle Ψ), I₂.map (H₁.mapCocycle Ψ)) =
      n • (I₁.map Ψ, I₂.map Ψ)
  ext
  · exact heigen₁ Ψ
  · have hΨ : H₁.mapCocycle Ψ = H₂.mapCocycle Ψ := by
      rw [hmap]
    rw [hΨ]
    exact heigen₂ Ψ

/--
Glued join readouts commute with quotient fusion and the combined join Hecke
lift.
-/
theorem glueOnSup_lift_productToSup_liftClass_onSup
    {B₁ B₂ : EichlerBoundaryCondition k}
    {A : Type*} [AddCommGroup A]
    (H₁ : RelativeEichlerHeckeLift B₁ p hp)
    (H₂ : RelativeEichlerHeckeLift B₂ p hp)
    (hH : H₁.mapCocycle = H₂.mapCocycle)
    (I₁ : RelativeEichlerCohomologyInvariant B₁ A)
    (I₂ : RelativeEichlerCohomologyInvariant B₂ A)
    (hI : I₁.map = I₂.map)
    (x : RelativeEichlerCohomologyClass B₁ × RelativeEichlerCohomologyClass B₂) :
    (I₁.glueOnSup I₂ hI).lift
        ((H₁.onSup H₂ hH).liftClass
          (RelativeEichlerCohomologyClass.productToSup B₁ B₂ x)) =
      I₁.lift (H₁.liftClass x.1) + I₂.lift (H₂.liftClass x.2) := by
  rw [productToSup_liftClass_onSup H₁ H₂ hH x,
    I₁.glueOnSup_lift_productToSup I₂ hI]

/--
If a glued join readout intertwines the shared cocycle-level Hecke lift with
an observable operator, it intertwines the combined join Hecke lift after
quotient descent.
-/
theorem glueOnSup_liftClass_onSup_intertwines
    {B₁ B₂ : EichlerBoundaryCondition k}
    {A : Type*} [AddCommGroup A]
    (H₁ : RelativeEichlerHeckeLift B₁ p hp)
    (H₂ : RelativeEichlerHeckeLift B₂ p hp)
    (hH : H₁.mapCocycle = H₂.mapCocycle)
    (I₁ : RelativeEichlerCohomologyInvariant B₁ A)
    (I₂ : RelativeEichlerCohomologyInvariant B₂ A)
    (hI : I₁.map = I₂.map)
    (T : A →+ A)
    (hintertwine : ∀ Ψ : EichlerCocycle k,
      I₁.map (H₁.mapCocycle Ψ) = T (I₁.map Ψ))
    (x : RelativeEichlerCohomologyClass (EichlerBoundaryCondition.sup B₁ B₂)) :
    (I₁.glueOnSup I₂ hI).lift ((H₁.onSup H₂ hH).liftClass x) =
      T ((I₁.glueOnSup I₂ hI).lift x) := by
  refine Quotient.inductionOn x ?_
  intro Ψ
  exact hintertwine Ψ

/--
If a glued join readout has an integer Hecke eigenvalue on the shared
cocycle-level lift, it has the same eigenvalue for the combined join lift.
-/
theorem glueOnSup_liftClass_onSup_zsmul
    {B₁ B₂ : EichlerBoundaryCondition k}
    {A : Type*} [AddCommGroup A]
    (H₁ : RelativeEichlerHeckeLift B₁ p hp)
    (H₂ : RelativeEichlerHeckeLift B₂ p hp)
    (hH : H₁.mapCocycle = H₂.mapCocycle)
    (I₁ : RelativeEichlerCohomologyInvariant B₁ A)
    (I₂ : RelativeEichlerCohomologyInvariant B₂ A)
    (hI : I₁.map = I₂.map)
    (n : ℤ)
    (heigen : ∀ Ψ : EichlerCocycle k,
      I₁.map (H₁.mapCocycle Ψ) = n • I₁.map Ψ)
    (x : RelativeEichlerCohomologyClass (EichlerBoundaryCondition.sup B₁ B₂)) :
    (I₁.glueOnSup I₂ hI).lift ((H₁.onSup H₂ hH).liftClass x) =
      n • (I₁.glueOnSup I₂ hI).lift x := by
  refine Quotient.inductionOn x ?_
  intro Ψ
  exact heigen Ψ

/--
Finite-rollout form of paired meet observer dynamics: componentwise
observable-operator laws survive every finite combined meet Hecke rollout.
-/
theorem pairOnInf_liftClass_onInf_iterate_intertwines
    {B₁ B₂ : EichlerBoundaryCondition k}
    {A₁ A₂ : Type*} [AddCommGroup A₁] [AddCommGroup A₂]
    (H₁ : RelativeEichlerHeckeLift B₁ p hp)
    (H₂ : RelativeEichlerHeckeLift B₂ p hp)
    (hmap : H₁.mapCocycle = H₂.mapCocycle)
    (I₁ : RelativeEichlerCohomologyInvariant B₁ A₁)
    (I₂ : RelativeEichlerCohomologyInvariant B₂ A₂)
    (T₁ : A₁ →+ A₁) (T₂ : A₂ →+ A₂)
    (hintertwine₁ : ∀ Ψ : EichlerCocycle k,
      I₁.map (H₁.mapCocycle Ψ) = T₁ (I₁.map Ψ))
    (hintertwine₂ : ∀ Ψ : EichlerCocycle k,
      I₂.map (H₂.mapCocycle Ψ) = T₂ (I₂.map Ψ))
    (n : ℕ)
    (x : RelativeEichlerCohomologyClass (EichlerBoundaryCondition.inf B₁ B₂)) :
    (I₁.pairOnInf I₂).lift
        (addHomIterate (H₁.onInf H₂ hmap).liftClass n x) =
      addHomIterate (prodMapAddHom T₁ T₂) n
        ((I₁.pairOnInf I₂).lift x) :=
  addHomIterate_intertwines
    (I₁.pairOnInf I₂).lift
    (H₁.onInf H₂ hmap).liftClass
    (prodMapAddHom T₁ T₂)
    (fun y => RelativeEichlerHeckeLift.pairOnInf_liftClass_onInf_intertwines
      H₁ H₂ hmap I₁ I₂ T₁ T₂ hintertwine₁ hintertwine₂ y)
    n x

/--
Finite-rollout form of the shared-integer-eigenvalue law for paired meet
observers.
-/
theorem pairOnInf_liftClass_onInf_iterate_zsmul
    {B₁ B₂ : EichlerBoundaryCondition k}
    {A₁ A₂ : Type*} [AddCommGroup A₁] [AddCommGroup A₂]
    (H₁ : RelativeEichlerHeckeLift B₁ p hp)
    (H₂ : RelativeEichlerHeckeLift B₂ p hp)
    (hmap : H₁.mapCocycle = H₂.mapCocycle)
    (I₁ : RelativeEichlerCohomologyInvariant B₁ A₁)
    (I₂ : RelativeEichlerCohomologyInvariant B₂ A₂)
    (n : ℤ)
    (heigen₁ : ∀ Ψ : EichlerCocycle k,
      I₁.map (H₁.mapCocycle Ψ) = n • I₁.map Ψ)
    (heigen₂ : ∀ Ψ : EichlerCocycle k,
      I₂.map (H₂.mapCocycle Ψ) = n • I₂.map Ψ)
    (m : ℕ)
    (x : RelativeEichlerCohomologyClass (EichlerBoundaryCondition.inf B₁ B₂)) :
    (I₁.pairOnInf I₂).lift
        (addHomIterate (H₁.onInf H₂ hmap).liftClass m x) =
      addHomIterate (zsmulAddHom n) m ((I₁.pairOnInf I₂).lift x) :=
  addHomIterate_intertwines
    (I₁.pairOnInf I₂).lift
    (H₁.onInf H₂ hmap).liftClass
    (zsmulAddHom n)
    (fun y => RelativeEichlerHeckeLift.pairOnInf_liftClass_onInf_zsmul
      H₁ H₂ hmap I₁ I₂ n heigen₁ heigen₂ y)
    m x

/--
Finite-rollout form of glued join observer dynamics: an observable-operator
law survives every finite combined join Hecke rollout.
-/
theorem glueOnSup_liftClass_onSup_iterate_intertwines
    {B₁ B₂ : EichlerBoundaryCondition k}
    {A : Type*} [AddCommGroup A]
    (H₁ : RelativeEichlerHeckeLift B₁ p hp)
    (H₂ : RelativeEichlerHeckeLift B₂ p hp)
    (hH : H₁.mapCocycle = H₂.mapCocycle)
    (I₁ : RelativeEichlerCohomologyInvariant B₁ A)
    (I₂ : RelativeEichlerCohomologyInvariant B₂ A)
    (hI : I₁.map = I₂.map)
    (T : A →+ A)
    (hintertwine : ∀ Ψ : EichlerCocycle k,
      I₁.map (H₁.mapCocycle Ψ) = T (I₁.map Ψ))
    (n : ℕ)
    (x : RelativeEichlerCohomologyClass (EichlerBoundaryCondition.sup B₁ B₂)) :
    (I₁.glueOnSup I₂ hI).lift
        (addHomIterate (H₁.onSup H₂ hH).liftClass n x) =
      addHomIterate T n ((I₁.glueOnSup I₂ hI).lift x) :=
  addHomIterate_intertwines
    (I₁.glueOnSup I₂ hI).lift
    (H₁.onSup H₂ hH).liftClass
    T
    (fun y => RelativeEichlerHeckeLift.glueOnSup_liftClass_onSup_intertwines
      H₁ H₂ hH I₁ I₂ hI T hintertwine y)
    n x

/--
Finite-rollout form of the integer-eigenvalue law for glued join observers.
-/
theorem glueOnSup_liftClass_onSup_iterate_zsmul
    {B₁ B₂ : EichlerBoundaryCondition k}
    {A : Type*} [AddCommGroup A]
    (H₁ : RelativeEichlerHeckeLift B₁ p hp)
    (H₂ : RelativeEichlerHeckeLift B₂ p hp)
    (hH : H₁.mapCocycle = H₂.mapCocycle)
    (I₁ : RelativeEichlerCohomologyInvariant B₁ A)
    (I₂ : RelativeEichlerCohomologyInvariant B₂ A)
    (hI : I₁.map = I₂.map)
    (n : ℤ)
    (heigen : ∀ Ψ : EichlerCocycle k,
      I₁.map (H₁.mapCocycle Ψ) = n • I₁.map Ψ)
    (m : ℕ)
    (x : RelativeEichlerCohomologyClass (EichlerBoundaryCondition.sup B₁ B₂)) :
    (I₁.glueOnSup I₂ hI).lift
        (addHomIterate (H₁.onSup H₂ hH).liftClass m x) =
      addHomIterate (zsmulAddHom n) m ((I₁.glueOnSup I₂ hI).lift x) :=
  addHomIterate_intertwines
    (I₁.glueOnSup I₂ hI).lift
    (H₁.onSup H₂ hH).liftClass
    (zsmulAddHom n)
    (fun y => RelativeEichlerHeckeLift.glueOnSup_liftClass_onSup_zsmul
      H₁ H₂ hH I₁ I₂ hI n heigen y)
    m x

/--
Paired meet observer indistinguishability is stable under every finite
combined meet Hecke rollout.
-/
theorem pairOnInf_liftClass_onInf_iterate_eq_of_lift_eq
    {B₁ B₂ : EichlerBoundaryCondition k}
    {A₁ A₂ : Type*} [AddCommGroup A₁] [AddCommGroup A₂]
    (H₁ : RelativeEichlerHeckeLift B₁ p hp)
    (H₂ : RelativeEichlerHeckeLift B₂ p hp)
    (hmap : H₁.mapCocycle = H₂.mapCocycle)
    (I₁ : RelativeEichlerCohomologyInvariant B₁ A₁)
    (I₂ : RelativeEichlerCohomologyInvariant B₂ A₂)
    (T₁ : A₁ →+ A₁) (T₂ : A₂ →+ A₂)
    (hintertwine₁ : ∀ Ψ : EichlerCocycle k,
      I₁.map (H₁.mapCocycle Ψ) = T₁ (I₁.map Ψ))
    (hintertwine₂ : ∀ Ψ : EichlerCocycle k,
      I₂.map (H₂.mapCocycle Ψ) = T₂ (I₂.map Ψ))
    (m : ℕ)
    {x y : RelativeEichlerCohomologyClass (EichlerBoundaryCondition.inf B₁ B₂)}
    (hxy : (I₁.pairOnInf I₂).lift x = (I₁.pairOnInf I₂).lift y) :
    (I₁.pairOnInf I₂).lift
        (addHomIterate (H₁.onInf H₂ hmap).liftClass m x) =
      (I₁.pairOnInf I₂).lift
        (addHomIterate (H₁.onInf H₂ hmap).liftClass m y) := by
  calc
    (I₁.pairOnInf I₂).lift
        (addHomIterate (H₁.onInf H₂ hmap).liftClass m x)
        =
      addHomIterate (prodMapAddHom T₁ T₂) m ((I₁.pairOnInf I₂).lift x) :=
        RelativeEichlerHeckeLift.pairOnInf_liftClass_onInf_iterate_intertwines
          H₁ H₂ hmap I₁ I₂ T₁ T₂ hintertwine₁ hintertwine₂ m x
    _ = addHomIterate (prodMapAddHom T₁ T₂) m ((I₁.pairOnInf I₂).lift y) :=
        addHomIterate_eq_of_eq (prodMapAddHom T₁ T₂) m hxy
    _ =
      (I₁.pairOnInf I₂).lift
        (addHomIterate (H₁.onInf H₂ hmap).liftClass m y) := by
        exact (RelativeEichlerHeckeLift.pairOnInf_liftClass_onInf_iterate_intertwines
          H₁ H₂ hmap I₁ I₂ T₁ T₂ hintertwine₁ hintertwine₂ m y).symm

/--
The kernel of a paired meet observer is stable under every finite combined
meet Hecke rollout.
-/
theorem pairOnInf_liftClass_onInf_iterate_eq_zero_of_lift_eq_zero
    {B₁ B₂ : EichlerBoundaryCondition k}
    {A₁ A₂ : Type*} [AddCommGroup A₁] [AddCommGroup A₂]
    (H₁ : RelativeEichlerHeckeLift B₁ p hp)
    (H₂ : RelativeEichlerHeckeLift B₂ p hp)
    (hmap : H₁.mapCocycle = H₂.mapCocycle)
    (I₁ : RelativeEichlerCohomologyInvariant B₁ A₁)
    (I₂ : RelativeEichlerCohomologyInvariant B₂ A₂)
    (T₁ : A₁ →+ A₁) (T₂ : A₂ →+ A₂)
    (hintertwine₁ : ∀ Ψ : EichlerCocycle k,
      I₁.map (H₁.mapCocycle Ψ) = T₁ (I₁.map Ψ))
    (hintertwine₂ : ∀ Ψ : EichlerCocycle k,
      I₂.map (H₂.mapCocycle Ψ) = T₂ (I₂.map Ψ))
    (m : ℕ)
    {x : RelativeEichlerCohomologyClass (EichlerBoundaryCondition.inf B₁ B₂)}
    (hx : (I₁.pairOnInf I₂).lift x = 0) :
    (I₁.pairOnInf I₂).lift
        (addHomIterate (H₁.onInf H₂ hmap).liftClass m x) = 0 := by
  calc
    (I₁.pairOnInf I₂).lift
        (addHomIterate (H₁.onInf H₂ hmap).liftClass m x)
        =
      addHomIterate (prodMapAddHom T₁ T₂) m ((I₁.pairOnInf I₂).lift x) :=
        RelativeEichlerHeckeLift.pairOnInf_liftClass_onInf_iterate_intertwines
          H₁ H₂ hmap I₁ I₂ T₁ T₂ hintertwine₁ hintertwine₂ m x
    _ = 0 := addHomIterate_eq_zero_of_eq_zero (prodMapAddHom T₁ T₂) m hx

/--
Paired meet observer indistinguishability is stable under every finite
shared-eigenvalue meet Hecke rollout.
-/
theorem pairOnInf_liftClass_onInf_iterate_zsmul_eq_of_lift_eq
    {B₁ B₂ : EichlerBoundaryCondition k}
    {A₁ A₂ : Type*} [AddCommGroup A₁] [AddCommGroup A₂]
    (H₁ : RelativeEichlerHeckeLift B₁ p hp)
    (H₂ : RelativeEichlerHeckeLift B₂ p hp)
    (hmap : H₁.mapCocycle = H₂.mapCocycle)
    (I₁ : RelativeEichlerCohomologyInvariant B₁ A₁)
    (I₂ : RelativeEichlerCohomologyInvariant B₂ A₂)
    (n : ℤ)
    (heigen₁ : ∀ Ψ : EichlerCocycle k,
      I₁.map (H₁.mapCocycle Ψ) = n • I₁.map Ψ)
    (heigen₂ : ∀ Ψ : EichlerCocycle k,
      I₂.map (H₂.mapCocycle Ψ) = n • I₂.map Ψ)
    (m : ℕ)
    {x y : RelativeEichlerCohomologyClass (EichlerBoundaryCondition.inf B₁ B₂)}
    (hxy : (I₁.pairOnInf I₂).lift x = (I₁.pairOnInf I₂).lift y) :
    (I₁.pairOnInf I₂).lift
        (addHomIterate (H₁.onInf H₂ hmap).liftClass m x) =
      (I₁.pairOnInf I₂).lift
        (addHomIterate (H₁.onInf H₂ hmap).liftClass m y) := by
  calc
    (I₁.pairOnInf I₂).lift
        (addHomIterate (H₁.onInf H₂ hmap).liftClass m x)
        =
      addHomIterate (zsmulAddHom n) m ((I₁.pairOnInf I₂).lift x) :=
        RelativeEichlerHeckeLift.pairOnInf_liftClass_onInf_iterate_zsmul
          H₁ H₂ hmap I₁ I₂ n heigen₁ heigen₂ m x
    _ = addHomIterate (zsmulAddHom n) m ((I₁.pairOnInf I₂).lift y) :=
        addHomIterate_eq_of_eq (zsmulAddHom n) m hxy
    _ =
      (I₁.pairOnInf I₂).lift
        (addHomIterate (H₁.onInf H₂ hmap).liftClass m y) := by
        exact (RelativeEichlerHeckeLift.pairOnInf_liftClass_onInf_iterate_zsmul
          H₁ H₂ hmap I₁ I₂ n heigen₁ heigen₂ m y).symm

/--
The kernel of a paired meet observer is stable under every finite
shared-eigenvalue meet Hecke rollout.
-/
theorem pairOnInf_liftClass_onInf_iterate_zsmul_eq_zero_of_lift_eq_zero
    {B₁ B₂ : EichlerBoundaryCondition k}
    {A₁ A₂ : Type*} [AddCommGroup A₁] [AddCommGroup A₂]
    (H₁ : RelativeEichlerHeckeLift B₁ p hp)
    (H₂ : RelativeEichlerHeckeLift B₂ p hp)
    (hmap : H₁.mapCocycle = H₂.mapCocycle)
    (I₁ : RelativeEichlerCohomologyInvariant B₁ A₁)
    (I₂ : RelativeEichlerCohomologyInvariant B₂ A₂)
    (n : ℤ)
    (heigen₁ : ∀ Ψ : EichlerCocycle k,
      I₁.map (H₁.mapCocycle Ψ) = n • I₁.map Ψ)
    (heigen₂ : ∀ Ψ : EichlerCocycle k,
      I₂.map (H₂.mapCocycle Ψ) = n • I₂.map Ψ)
    (m : ℕ)
    {x : RelativeEichlerCohomologyClass (EichlerBoundaryCondition.inf B₁ B₂)}
    (hx : (I₁.pairOnInf I₂).lift x = 0) :
    (I₁.pairOnInf I₂).lift
        (addHomIterate (H₁.onInf H₂ hmap).liftClass m x) = 0 := by
  calc
    (I₁.pairOnInf I₂).lift
        (addHomIterate (H₁.onInf H₂ hmap).liftClass m x)
        =
      addHomIterate (zsmulAddHom n) m ((I₁.pairOnInf I₂).lift x) :=
        RelativeEichlerHeckeLift.pairOnInf_liftClass_onInf_iterate_zsmul
          H₁ H₂ hmap I₁ I₂ n heigen₁ heigen₂ m x
    _ = 0 := addHomIterate_eq_zero_of_eq_zero (zsmulAddHom n) m hx

/--
Glued join observer indistinguishability is stable under every finite
combined join Hecke rollout.
-/
theorem glueOnSup_liftClass_onSup_iterate_eq_of_lift_eq
    {B₁ B₂ : EichlerBoundaryCondition k}
    {A : Type*} [AddCommGroup A]
    (H₁ : RelativeEichlerHeckeLift B₁ p hp)
    (H₂ : RelativeEichlerHeckeLift B₂ p hp)
    (hH : H₁.mapCocycle = H₂.mapCocycle)
    (I₁ : RelativeEichlerCohomologyInvariant B₁ A)
    (I₂ : RelativeEichlerCohomologyInvariant B₂ A)
    (hI : I₁.map = I₂.map)
    (T : A →+ A)
    (hintertwine : ∀ Ψ : EichlerCocycle k,
      I₁.map (H₁.mapCocycle Ψ) = T (I₁.map Ψ))
    (m : ℕ)
    {x y : RelativeEichlerCohomologyClass (EichlerBoundaryCondition.sup B₁ B₂)}
    (hxy : (I₁.glueOnSup I₂ hI).lift x =
      (I₁.glueOnSup I₂ hI).lift y) :
    (I₁.glueOnSup I₂ hI).lift
        (addHomIterate (H₁.onSup H₂ hH).liftClass m x) =
      (I₁.glueOnSup I₂ hI).lift
        (addHomIterate (H₁.onSup H₂ hH).liftClass m y) := by
  calc
    (I₁.glueOnSup I₂ hI).lift
        (addHomIterate (H₁.onSup H₂ hH).liftClass m x)
        =
      addHomIterate T m ((I₁.glueOnSup I₂ hI).lift x) :=
        RelativeEichlerHeckeLift.glueOnSup_liftClass_onSup_iterate_intertwines
          H₁ H₂ hH I₁ I₂ hI T hintertwine m x
    _ = addHomIterate T m ((I₁.glueOnSup I₂ hI).lift y) :=
        addHomIterate_eq_of_eq T m hxy
    _ =
      (I₁.glueOnSup I₂ hI).lift
        (addHomIterate (H₁.onSup H₂ hH).liftClass m y) := by
        exact (RelativeEichlerHeckeLift.glueOnSup_liftClass_onSup_iterate_intertwines
          H₁ H₂ hH I₁ I₂ hI T hintertwine m y).symm

/--
The kernel of a glued join observer is stable under every finite combined
join Hecke rollout.
-/
theorem glueOnSup_liftClass_onSup_iterate_eq_zero_of_lift_eq_zero
    {B₁ B₂ : EichlerBoundaryCondition k}
    {A : Type*} [AddCommGroup A]
    (H₁ : RelativeEichlerHeckeLift B₁ p hp)
    (H₂ : RelativeEichlerHeckeLift B₂ p hp)
    (hH : H₁.mapCocycle = H₂.mapCocycle)
    (I₁ : RelativeEichlerCohomologyInvariant B₁ A)
    (I₂ : RelativeEichlerCohomologyInvariant B₂ A)
    (hI : I₁.map = I₂.map)
    (T : A →+ A)
    (hintertwine : ∀ Ψ : EichlerCocycle k,
      I₁.map (H₁.mapCocycle Ψ) = T (I₁.map Ψ))
    (m : ℕ)
    {x : RelativeEichlerCohomologyClass (EichlerBoundaryCondition.sup B₁ B₂)}
    (hx : (I₁.glueOnSup I₂ hI).lift x = 0) :
    (I₁.glueOnSup I₂ hI).lift
        (addHomIterate (H₁.onSup H₂ hH).liftClass m x) = 0 := by
  calc
    (I₁.glueOnSup I₂ hI).lift
        (addHomIterate (H₁.onSup H₂ hH).liftClass m x)
        =
      addHomIterate T m ((I₁.glueOnSup I₂ hI).lift x) :=
        RelativeEichlerHeckeLift.glueOnSup_liftClass_onSup_iterate_intertwines
          H₁ H₂ hH I₁ I₂ hI T hintertwine m x
    _ = 0 := addHomIterate_eq_zero_of_eq_zero T m hx

/--
Glued join observer indistinguishability is stable under every finite
integer-eigenvalue join Hecke rollout.
-/
theorem glueOnSup_liftClass_onSup_iterate_zsmul_eq_of_lift_eq
    {B₁ B₂ : EichlerBoundaryCondition k}
    {A : Type*} [AddCommGroup A]
    (H₁ : RelativeEichlerHeckeLift B₁ p hp)
    (H₂ : RelativeEichlerHeckeLift B₂ p hp)
    (hH : H₁.mapCocycle = H₂.mapCocycle)
    (I₁ : RelativeEichlerCohomologyInvariant B₁ A)
    (I₂ : RelativeEichlerCohomologyInvariant B₂ A)
    (hI : I₁.map = I₂.map)
    (n : ℤ)
    (heigen : ∀ Ψ : EichlerCocycle k,
      I₁.map (H₁.mapCocycle Ψ) = n • I₁.map Ψ)
    (m : ℕ)
    {x y : RelativeEichlerCohomologyClass (EichlerBoundaryCondition.sup B₁ B₂)}
    (hxy : (I₁.glueOnSup I₂ hI).lift x =
      (I₁.glueOnSup I₂ hI).lift y) :
    (I₁.glueOnSup I₂ hI).lift
        (addHomIterate (H₁.onSup H₂ hH).liftClass m x) =
      (I₁.glueOnSup I₂ hI).lift
        (addHomIterate (H₁.onSup H₂ hH).liftClass m y) := by
  calc
    (I₁.glueOnSup I₂ hI).lift
        (addHomIterate (H₁.onSup H₂ hH).liftClass m x)
        =
      addHomIterate (zsmulAddHom n) m ((I₁.glueOnSup I₂ hI).lift x) :=
        RelativeEichlerHeckeLift.glueOnSup_liftClass_onSup_iterate_zsmul
          H₁ H₂ hH I₁ I₂ hI n heigen m x
    _ = addHomIterate (zsmulAddHom n) m ((I₁.glueOnSup I₂ hI).lift y) :=
        addHomIterate_eq_of_eq (zsmulAddHom n) m hxy
    _ =
      (I₁.glueOnSup I₂ hI).lift
        (addHomIterate (H₁.onSup H₂ hH).liftClass m y) := by
        exact (RelativeEichlerHeckeLift.glueOnSup_liftClass_onSup_iterate_zsmul
          H₁ H₂ hH I₁ I₂ hI n heigen m y).symm

/--
The kernel of a glued join observer is stable under every finite
integer-eigenvalue join Hecke rollout.
-/
theorem glueOnSup_liftClass_onSup_iterate_zsmul_eq_zero_of_lift_eq_zero
    {B₁ B₂ : EichlerBoundaryCondition k}
    {A : Type*} [AddCommGroup A]
    (H₁ : RelativeEichlerHeckeLift B₁ p hp)
    (H₂ : RelativeEichlerHeckeLift B₂ p hp)
    (hH : H₁.mapCocycle = H₂.mapCocycle)
    (I₁ : RelativeEichlerCohomologyInvariant B₁ A)
    (I₂ : RelativeEichlerCohomologyInvariant B₂ A)
    (hI : I₁.map = I₂.map)
    (n : ℤ)
    (heigen : ∀ Ψ : EichlerCocycle k,
      I₁.map (H₁.mapCocycle Ψ) = n • I₁.map Ψ)
    (m : ℕ)
    {x : RelativeEichlerCohomologyClass (EichlerBoundaryCondition.sup B₁ B₂)}
    (hx : (I₁.glueOnSup I₂ hI).lift x = 0) :
    (I₁.glueOnSup I₂ hI).lift
        (addHomIterate (H₁.onSup H₂ hH).liftClass m x) = 0 := by
  calc
    (I₁.glueOnSup I₂ hI).lift
        (addHomIterate (H₁.onSup H₂ hH).liftClass m x)
        =
      addHomIterate (zsmulAddHom n) m ((I₁.glueOnSup I₂ hI).lift x) :=
        RelativeEichlerHeckeLift.glueOnSup_liftClass_onSup_iterate_zsmul
          H₁ H₂ hH I₁ I₂ hI n heigen m x
    _ = 0 := addHomIterate_eq_zero_of_eq_zero (zsmulAddHom n) m hx

/--
Naturality of descended relative Hecke maps with respect to refinement of
boundary conditions.
-/
theorem mapOfRefines_liftClass
    {B₁ B₂ : EichlerBoundaryCondition k}
    (hB : EichlerBoundaryCondition.Refines B₁ B₂)
    (H₁ : RelativeEichlerHeckeLift B₁ p hp)
    (H₂ : RelativeEichlerHeckeLift B₂ p hp)
    (hmap : H₁.mapCocycle = H₂.mapCocycle)
    (x : RelativeEichlerCohomologyClass B₁) :
    RelativeEichlerCohomologyClass.mapOfRefines hB (H₁.liftClass x) =
      H₂.liftClass (RelativeEichlerCohomologyClass.mapOfRefines hB x) := by
  refine Quotient.inductionOn x ?_
  intro Ψ
  change RelativeEichlerCohomologyClass.of (B := B₂) (H₁.mapCocycle Ψ) =
    RelativeEichlerCohomologyClass.of (B := B₂) (H₂.mapCocycle Ψ)
  rw [hmap]

/--
Hecke naturality for quotient equivalences induced by mutual refinement.
-/
theorem addEquivOfRefines_liftClass
    {B₁ B₂ : EichlerBoundaryCondition k}
    (h₁₂ : EichlerBoundaryCondition.Refines B₁ B₂)
    (h₂₁ : EichlerBoundaryCondition.Refines B₂ B₁)
    (H₁ : RelativeEichlerHeckeLift B₁ p hp)
    (H₂ : RelativeEichlerHeckeLift B₂ p hp)
    (hmap : H₁.mapCocycle = H₂.mapCocycle)
    (x : RelativeEichlerCohomologyClass B₁) :
    RelativeEichlerCohomologyClass.addEquivOfRefines h₁₂ h₂₁
        (H₁.liftClass x) =
      H₂.liftClass
        (RelativeEichlerCohomologyClass.addEquivOfRefines h₁₂ h₂₁ x) :=
  RelativeEichlerHeckeLift.mapOfRefines_liftClass h₁₂ H₁ H₂ hmap x

/--
Finite-rollout naturality of descended relative Hecke maps with respect to
boundary-condition refinement.
-/
theorem mapOfRefines_liftClass_iterate
    {B₁ B₂ : EichlerBoundaryCondition k}
    (hB : EichlerBoundaryCondition.Refines B₁ B₂)
    (H₁ : RelativeEichlerHeckeLift B₁ p hp)
    (H₂ : RelativeEichlerHeckeLift B₂ p hp)
    (hmap : H₁.mapCocycle = H₂.mapCocycle)
    (n : ℕ) (x : RelativeEichlerCohomologyClass B₁) :
    RelativeEichlerCohomologyClass.mapOfRefines hB
        (addHomIterate H₁.liftClass n x) =
      addHomIterate H₂.liftClass n
        (RelativeEichlerCohomologyClass.mapOfRefines hB x) :=
  addHomIterate_intertwines
    (RelativeEichlerCohomologyClass.mapOfRefines hB)
    H₁.liftClass H₂.liftClass
    (fun y => RelativeEichlerHeckeLift.mapOfRefines_liftClass hB H₁ H₂ hmap y)
    n x

/--
Finite-rollout Hecke naturality for quotient equivalences induced by mutual
boundary-condition refinement.
-/
theorem addEquivOfRefines_liftClass_iterate
    {B₁ B₂ : EichlerBoundaryCondition k}
    (h₁₂ : EichlerBoundaryCondition.Refines B₁ B₂)
    (h₂₁ : EichlerBoundaryCondition.Refines B₂ B₁)
    (H₁ : RelativeEichlerHeckeLift B₁ p hp)
    (H₂ : RelativeEichlerHeckeLift B₂ p hp)
    (hmap : H₁.mapCocycle = H₂.mapCocycle)
    (n : ℕ) (x : RelativeEichlerCohomologyClass B₁) :
    RelativeEichlerCohomologyClass.addEquivOfRefines h₁₂ h₂₁
        (addHomIterate H₁.liftClass n x) =
      addHomIterate H₂.liftClass n
        (RelativeEichlerCohomologyClass.addEquivOfRefines h₁₂ h₂₁ x) :=
  RelativeEichlerHeckeLift.mapOfRefines_liftClass_iterate h₁₂ H₁ H₂ hmap n x

/--
The meet Hecke lift commutes with projection to the two component quotients
for every finite Hecke rollout.
-/
theorem infToProduct_liftClass_onInf_iterate
    {B₁ B₂ : EichlerBoundaryCondition k}
    (H₁ : RelativeEichlerHeckeLift B₁ p hp)
    (H₂ : RelativeEichlerHeckeLift B₂ p hp)
    (hmap : H₁.mapCocycle = H₂.mapCocycle)
    (n : ℕ)
    (x : RelativeEichlerCohomologyClass (EichlerBoundaryCondition.inf B₁ B₂)) :
    RelativeEichlerCohomologyClass.infToProduct B₁ B₂
        (addHomIterate (H₁.onInf H₂ hmap).liftClass n x) =
      (addHomIterate H₁.liftClass n
          (RelativeEichlerCohomologyClass.mapOfRefines
            (EichlerBoundaryCondition.inf_refines_left B₁ B₂) x),
        addHomIterate H₂.liftClass n
          (RelativeEichlerCohomologyClass.mapOfRefines
            (EichlerBoundaryCondition.inf_refines_right B₁ B₂) x)) := by
  have hleft :=
    RelativeEichlerHeckeLift.mapOfRefines_liftClass_iterate
      (EichlerBoundaryCondition.inf_refines_left B₁ B₂)
      (H₁.onInf H₂ hmap) H₁ rfl n x
  have hright :=
    RelativeEichlerHeckeLift.mapOfRefines_liftClass_iterate
      (EichlerBoundaryCondition.inf_refines_right B₁ B₂)
      (H₁.onInf H₂ hmap) H₂ hmap n x
  change
    (RelativeEichlerCohomologyClass.mapOfRefines
        (EichlerBoundaryCondition.inf_refines_left B₁ B₂)
        (addHomIterate (H₁.onInf H₂ hmap).liftClass n x),
      RelativeEichlerCohomologyClass.mapOfRefines
        (EichlerBoundaryCondition.inf_refines_right B₁ B₂)
        (addHomIterate (H₁.onInf H₂ hmap).liftClass n x)) =
      (addHomIterate H₁.liftClass n
          (RelativeEichlerCohomologyClass.mapOfRefines
            (EichlerBoundaryCondition.inf_refines_left B₁ B₂) x),
        addHomIterate H₂.liftClass n
          (RelativeEichlerCohomologyClass.mapOfRefines
            (EichlerBoundaryCondition.inf_refines_right B₁ B₂) x))
  exact Prod.ext hleft hright

/--
The join Hecke lift commutes with quotient fusion for every finite Hecke
rollout.
-/
theorem productToSup_liftClass_onSup_iterate
    {B₁ B₂ : EichlerBoundaryCondition k}
    (H₁ : RelativeEichlerHeckeLift B₁ p hp)
    (H₂ : RelativeEichlerHeckeLift B₂ p hp)
    (hmap : H₁.mapCocycle = H₂.mapCocycle)
    (n : ℕ)
    (x : RelativeEichlerCohomologyClass B₁ × RelativeEichlerCohomologyClass B₂) :
    addHomIterate (H₁.onSup H₂ hmap).liftClass n
        (RelativeEichlerCohomologyClass.productToSup B₁ B₂ x) =
      RelativeEichlerCohomologyClass.productToSup B₁ B₂
        (addHomIterate H₁.liftClass n x.1,
          addHomIterate H₂.liftClass n x.2) := by
  induction n generalizing x with
  | zero =>
      rfl
  | succ n ih =>
      rcases x with ⟨x₁, x₂⟩
      calc
        addHomIterate (H₁.onSup H₂ hmap).liftClass (n + 1)
            (RelativeEichlerCohomologyClass.productToSup B₁ B₂ (x₁, x₂))
            =
          (H₁.onSup H₂ hmap).liftClass
            (addHomIterate (H₁.onSup H₂ hmap).liftClass n
              (RelativeEichlerCohomologyClass.productToSup B₁ B₂ (x₁, x₂))) := rfl
        _ =
          (H₁.onSup H₂ hmap).liftClass
            (RelativeEichlerCohomologyClass.productToSup B₁ B₂
              (addHomIterate H₁.liftClass n x₁,
                addHomIterate H₂.liftClass n x₂)) := by
              rw [ih (x₁, x₂)]
        _ =
          RelativeEichlerCohomologyClass.productToSup B₁ B₂
            (H₁.liftClass (addHomIterate H₁.liftClass n x₁),
              H₂.liftClass (addHomIterate H₂.liftClass n x₂)) := by
              exact RelativeEichlerHeckeLift.productToSup_liftClass_onSup
                H₁ H₂ hmap
                (addHomIterate H₁.liftClass n x₁,
                  addHomIterate H₂.liftClass n x₂)
        _ =
          RelativeEichlerCohomologyClass.productToSup B₁ B₂
            (addHomIterate H₁.liftClass (n + 1) x₁,
              addHomIterate H₂.liftClass (n + 1) x₂) := rfl

/--
Direct finite-rollout readout formula for paired meet observers: the paired
readout after `n` combined meet Hecke steps is the pair of component readouts
after `n` component Hecke steps.
-/
theorem pairOnInf_lift_liftClass_onInf_iterate
    {B₁ B₂ : EichlerBoundaryCondition k}
    {A₁ A₂ : Type*} [AddCommGroup A₁] [AddCommGroup A₂]
    (H₁ : RelativeEichlerHeckeLift B₁ p hp)
    (H₂ : RelativeEichlerHeckeLift B₂ p hp)
    (hmap : H₁.mapCocycle = H₂.mapCocycle)
    (I₁ : RelativeEichlerCohomologyInvariant B₁ A₁)
    (I₂ : RelativeEichlerCohomologyInvariant B₂ A₂)
    (n : ℕ)
    (x : RelativeEichlerCohomologyClass (EichlerBoundaryCondition.inf B₁ B₂)) :
    (I₁.pairOnInf I₂).lift
        (addHomIterate (H₁.onInf H₂ hmap).liftClass n x) =
      (I₁.lift
          (addHomIterate H₁.liftClass n
            (RelativeEichlerCohomologyClass.mapOfRefines
              (EichlerBoundaryCondition.inf_refines_left B₁ B₂) x)),
        I₂.lift
          (addHomIterate H₂.liftClass n
            (RelativeEichlerCohomologyClass.mapOfRefines
              (EichlerBoundaryCondition.inf_refines_right B₁ B₂) x))) := by
  rw [I₁.pairOnInf_lift_infToProduct I₂
    (addHomIterate (H₁.onInf H₂ hmap).liftClass n x)]
  rw [RelativeEichlerHeckeLift.infToProduct_liftClass_onInf_iterate H₁ H₂ hmap n x]

/--
Componentwise form of finite paired-meet observable dynamics.
-/
theorem pairOnInf_liftClass_onInf_iterate_intertwines_components
    {B₁ B₂ : EichlerBoundaryCondition k}
    {A₁ A₂ : Type*} [AddCommGroup A₁] [AddCommGroup A₂]
    (H₁ : RelativeEichlerHeckeLift B₁ p hp)
    (H₂ : RelativeEichlerHeckeLift B₂ p hp)
    (hmap : H₁.mapCocycle = H₂.mapCocycle)
    (I₁ : RelativeEichlerCohomologyInvariant B₁ A₁)
    (I₂ : RelativeEichlerCohomologyInvariant B₂ A₂)
    (T₁ : A₁ →+ A₁) (T₂ : A₂ →+ A₂)
    (hintertwine₁ : ∀ Ψ : EichlerCocycle k,
      I₁.map (H₁.mapCocycle Ψ) = T₁ (I₁.map Ψ))
    (hintertwine₂ : ∀ Ψ : EichlerCocycle k,
      I₂.map (H₂.mapCocycle Ψ) = T₂ (I₂.map Ψ))
    (n : ℕ)
    (x : RelativeEichlerCohomologyClass (EichlerBoundaryCondition.inf B₁ B₂)) :
    (I₁.pairOnInf I₂).lift
        (addHomIterate (H₁.onInf H₂ hmap).liftClass n x) =
      (addHomIterate T₁ n ((I₁.pairOnInf I₂).lift x).1,
        addHomIterate T₂ n ((I₁.pairOnInf I₂).lift x).2) := by
  rw [RelativeEichlerHeckeLift.pairOnInf_liftClass_onInf_iterate_intertwines
    H₁ H₂ hmap I₁ I₂ T₁ T₂ hintertwine₁ hintertwine₂ n x]
  exact prodMapAddHom_iterate_apply T₁ T₂ n ((I₁.pairOnInf I₂).lift x)

/--
Direct finite-rollout readout formula for glued join observers over a fused
class: the glued readout after `n` combined join Hecke steps is the sum of
the two component readouts after `n` component Hecke steps.
-/
theorem glueOnSup_lift_productToSup_liftClass_onSup_iterate
    {B₁ B₂ : EichlerBoundaryCondition k}
    {A : Type*} [AddCommGroup A]
    (H₁ : RelativeEichlerHeckeLift B₁ p hp)
    (H₂ : RelativeEichlerHeckeLift B₂ p hp)
    (hH : H₁.mapCocycle = H₂.mapCocycle)
    (I₁ : RelativeEichlerCohomologyInvariant B₁ A)
    (I₂ : RelativeEichlerCohomologyInvariant B₂ A)
    (hI : I₁.map = I₂.map)
    (n : ℕ)
    (x : RelativeEichlerCohomologyClass B₁ × RelativeEichlerCohomologyClass B₂) :
    (I₁.glueOnSup I₂ hI).lift
        (addHomIterate (H₁.onSup H₂ hH).liftClass n
          (RelativeEichlerCohomologyClass.productToSup B₁ B₂ x)) =
      I₁.lift (addHomIterate H₁.liftClass n x.1) +
        I₂.lift (addHomIterate H₂.liftClass n x.2) := by
  rw [RelativeEichlerHeckeLift.productToSup_liftClass_onSup_iterate H₁ H₂ hH n x]
  rw [I₁.glueOnSup_lift_productToSup I₂ hI]

/--
A packaged relative observer system: a relative quotient, a Hecke lift on it,
an additive readout invariant, and an additive observable dynamics on readout
space that matches the cocycle-level Hecke lift.
-/
structure ObserverSystem
    {k : ℤ} (B : EichlerBoundaryCondition k) (p : ℕ) (hp : 0 < p)
    (A : Type*) [AddCommGroup A] where
  /-- The certified relative Hecke dynamics. -/
  hecke : RelativeEichlerHeckeLift B p hp
  /-- The quotient-compatible readout invariant. -/
  invariant : RelativeEichlerCohomologyInvariant B A
  /-- The induced dynamics on readout space. -/
  observable : A →+ A
  /-- The readout sees cocycle-level Hecke dynamics as `observable`. -/
  intertwines : ∀ Ψ : EichlerCocycle k,
    invariant.map (hecke.mapCocycle Ψ) = observable (invariant.map Ψ)

namespace ObserverSystem

variable {k : ℤ} {B : EichlerBoundaryCondition k} {p : ℕ} {hp : 0 < p}
variable {A : Type*} [AddCommGroup A]

/-- One-step quotient-level observable law for a packaged observer system. -/
theorem lift_intertwines
    (S : ObserverSystem B p hp A) (x : RelativeEichlerCohomologyClass B) :
    S.invariant.lift (S.hecke.liftClass x) =
      S.observable (S.invariant.lift x) :=
  S.hecke.invariant_liftClass_intertwines
    S.invariant S.observable S.intertwines x

/-- Finite-rollout quotient-level observable law for a packaged observer system. -/
theorem iterate_intertwines
    (S : ObserverSystem B p hp A) (n : ℕ)
    (x : RelativeEichlerCohomologyClass B) :
    S.invariant.lift (addHomIterate S.hecke.liftClass n x) =
      addHomIterate S.observable n (S.invariant.lift x) :=
  S.hecke.invariant_liftClass_iterate_intertwines
    S.invariant S.observable S.intertwines n x

/-- Readout indistinguishability is stable for one packaged Hecke step. -/
theorem lift_eq_of_lift_eq
    (S : ObserverSystem B p hp A) {x y : RelativeEichlerCohomologyClass B}
    (hxy : S.invariant.lift x = S.invariant.lift y) :
    S.invariant.lift (S.hecke.liftClass x) =
      S.invariant.lift (S.hecke.liftClass y) :=
  S.hecke.invariant_liftClass_eq_of_lift_eq
    S.invariant S.observable S.intertwines hxy

/-- The readout kernel is stable for one packaged Hecke step. -/
theorem lift_eq_zero_of_lift_eq_zero
    (S : ObserverSystem B p hp A) {x : RelativeEichlerCohomologyClass B}
    (hx : S.invariant.lift x = 0) :
    S.invariant.lift (S.hecke.liftClass x) = 0 :=
  S.hecke.invariant_liftClass_eq_zero_of_lift_eq_zero
    S.invariant S.observable S.intertwines hx

/-- Readout indistinguishability is stable for every finite packaged rollout. -/
theorem iterate_eq_of_lift_eq
    (S : ObserverSystem B p hp A) (n : ℕ)
    {x y : RelativeEichlerCohomologyClass B}
    (hxy : S.invariant.lift x = S.invariant.lift y) :
    S.invariant.lift (addHomIterate S.hecke.liftClass n x) =
      S.invariant.lift (addHomIterate S.hecke.liftClass n y) :=
  S.hecke.invariant_liftClass_iterate_eq_of_lift_eq
    S.invariant S.observable S.intertwines n hxy

/-- The readout kernel is stable for every finite packaged rollout. -/
theorem iterate_eq_zero_of_lift_eq_zero
    (S : ObserverSystem B p hp A) (n : ℕ)
    {x : RelativeEichlerCohomologyClass B}
    (hx : S.invariant.lift x = 0) :
    S.invariant.lift (addHomIterate S.hecke.liftClass n x) = 0 :=
  S.hecke.invariant_liftClass_iterate_eq_zero_of_lift_eq_zero
    S.invariant S.observable S.intertwines n hx

/--
Restrict a packaged observer system along a boundary refinement.  If `B₁`
is finer than `B₂`, an observer on the coarser quotient `B₂` pulls back to
an observer on `B₁` for any finer Hecke lift with the same cocycle-level map.
-/
def restrictOfRefines
    {B₁ B₂ : EichlerBoundaryCondition k}
    (S : ObserverSystem B₂ p hp A)
    (hB : EichlerBoundaryCondition.Refines B₁ B₂)
    (H₁ : RelativeEichlerHeckeLift B₁ p hp)
    (hmap : H₁.mapCocycle = S.hecke.mapCocycle) :
    ObserverSystem B₁ p hp A where
  hecke := H₁
  invariant := S.invariant.restrictOfRefines hB
  observable := S.observable
  intertwines := by
    intro Ψ
    change S.invariant.map (H₁.mapCocycle Ψ) =
      S.observable (S.invariant.map Ψ)
    rw [hmap]
    exact S.intertwines Ψ

/--
The readout of a restricted observer is the original readout after the
canonical refinement map on relative cohomology classes.
-/
theorem restrictOfRefines_lift_eq_lift_mapOfRefines
    {B₁ B₂ : EichlerBoundaryCondition k}
    (S : ObserverSystem B₂ p hp A)
    (hB : EichlerBoundaryCondition.Refines B₁ B₂)
    (H₁ : RelativeEichlerHeckeLift B₁ p hp)
    (hmap : H₁.mapCocycle = S.hecke.mapCocycle)
    (x : RelativeEichlerCohomologyClass B₁) :
    (S.restrictOfRefines hB H₁ hmap).invariant.lift x =
      S.invariant.lift (RelativeEichlerCohomologyClass.mapOfRefines hB x) :=
  S.invariant.restrictOfRefines_lift_eq_lift_mapOfRefines hB x

/--
The same restricted-observer readout law, stated using the quotient
equivalence induced by mutual boundary-condition refinement.
-/
theorem restrictOfRefines_lift_eq_lift_addEquivOfRefines
    {B₁ B₂ : EichlerBoundaryCondition k}
    (S : ObserverSystem B₂ p hp A)
    (h₁₂ : EichlerBoundaryCondition.Refines B₁ B₂)
    (h₂₁ : EichlerBoundaryCondition.Refines B₂ B₁)
    (H₁ : RelativeEichlerHeckeLift B₁ p hp)
    (hmap : H₁.mapCocycle = S.hecke.mapCocycle)
    (x : RelativeEichlerCohomologyClass B₁) :
    (S.restrictOfRefines h₁₂ H₁ hmap).invariant.lift x =
      S.invariant.lift
        (RelativeEichlerCohomologyClass.addEquivOfRefines h₁₂ h₂₁ x) :=
  S.restrictOfRefines_lift_eq_lift_mapOfRefines h₁₂ H₁ hmap x

/--
Finite-rollout observer dynamics survives restriction along a boundary
refinement.
-/
theorem restrictOfRefines_iterate_intertwines
    {B₁ B₂ : EichlerBoundaryCondition k}
    (S : ObserverSystem B₂ p hp A)
    (hB : EichlerBoundaryCondition.Refines B₁ B₂)
    (H₁ : RelativeEichlerHeckeLift B₁ p hp)
    (hmap : H₁.mapCocycle = S.hecke.mapCocycle)
    (n : ℕ) (x : RelativeEichlerCohomologyClass B₁) :
    (S.restrictOfRefines hB H₁ hmap).invariant.lift
        (addHomIterate H₁.liftClass n x) =
      addHomIterate S.observable n
        ((S.restrictOfRefines hB H₁ hmap).invariant.lift x) :=
  (S.restrictOfRefines hB H₁ hmap).iterate_intertwines n x

/--
Fine-boundary rollout followed by the restricted readout agrees with
coarse-boundary rollout after applying the refinement map.
-/
theorem restrictOfRefines_lift_iterate_eq_lift_mapOfRefines_iterate
    {B₁ B₂ : EichlerBoundaryCondition k}
    (S : ObserverSystem B₂ p hp A)
    (hB : EichlerBoundaryCondition.Refines B₁ B₂)
    (H₁ : RelativeEichlerHeckeLift B₁ p hp)
    (hmap : H₁.mapCocycle = S.hecke.mapCocycle)
    (n : ℕ) (x : RelativeEichlerCohomologyClass B₁) :
    (S.restrictOfRefines hB H₁ hmap).invariant.lift
        (addHomIterate H₁.liftClass n x) =
      S.invariant.lift
        (addHomIterate S.hecke.liftClass n
          (RelativeEichlerCohomologyClass.mapOfRefines hB x)) := by
  calc
    (S.restrictOfRefines hB H₁ hmap).invariant.lift
        (addHomIterate H₁.liftClass n x)
        =
      S.invariant.lift
        (RelativeEichlerCohomologyClass.mapOfRefines hB
          (addHomIterate H₁.liftClass n x)) :=
        S.restrictOfRefines_lift_eq_lift_mapOfRefines
          hB H₁ hmap (addHomIterate H₁.liftClass n x)
    _ =
      S.invariant.lift
        (addHomIterate S.hecke.liftClass n
          (RelativeEichlerCohomologyClass.mapOfRefines hB x)) := by
        rw [RelativeEichlerHeckeLift.mapOfRefines_liftClass_iterate
          hB H₁ S.hecke hmap n x]

/--
Fine-boundary rollout followed by the restricted readout agrees with
coarse-boundary rollout after applying the mutual-refinement quotient
equivalence.
-/
theorem restrictOfRefines_lift_iterate_eq_lift_addEquivOfRefines_iterate
    {B₁ B₂ : EichlerBoundaryCondition k}
    (S : ObserverSystem B₂ p hp A)
    (h₁₂ : EichlerBoundaryCondition.Refines B₁ B₂)
    (h₂₁ : EichlerBoundaryCondition.Refines B₂ B₁)
    (H₁ : RelativeEichlerHeckeLift B₁ p hp)
    (hmap : H₁.mapCocycle = S.hecke.mapCocycle)
    (n : ℕ) (x : RelativeEichlerCohomologyClass B₁) :
    (S.restrictOfRefines h₁₂ H₁ hmap).invariant.lift
        (addHomIterate H₁.liftClass n x) =
      S.invariant.lift
        (addHomIterate S.hecke.liftClass n
          (RelativeEichlerCohomologyClass.addEquivOfRefines h₁₂ h₂₁ x)) :=
  S.restrictOfRefines_lift_iterate_eq_lift_mapOfRefines_iterate
    h₁₂ H₁ hmap n x

/--
Observer readouts are invariant under the quotient equivalence induced by
mutual boundary-condition refinement, when the observers have the same
cocycle-level readout.
-/
theorem addEquivOfRefines_lift_eq
    {B₁ B₂ : EichlerBoundaryCondition k}
    (S₁ : ObserverSystem B₁ p hp A)
    (S₂ : ObserverSystem B₂ p hp A)
    (hI : S₁.invariant.map = S₂.invariant.map)
    (h₁₂ : EichlerBoundaryCondition.Refines B₁ B₂)
    (h₂₁ : EichlerBoundaryCondition.Refines B₂ B₁)
    (x : RelativeEichlerCohomologyClass B₁) :
    S₂.invariant.lift
        (RelativeEichlerCohomologyClass.addEquivOfRefines h₁₂ h₂₁ x) =
      S₁.invariant.lift x :=
  RelativeEichlerCohomologyInvariant.addEquivOfRefines_lift_eq
    S₁.invariant S₂.invariant hI h₁₂ h₂₁ x

/--
Finite Hecke rollouts are readout-equivalent across mutually refined observer
systems with the same cocycle-level Hecke map and readout.
-/
theorem addEquivOfRefines_lift_iterate_eq
    {B₁ B₂ : EichlerBoundaryCondition k}
    (S₁ : ObserverSystem B₁ p hp A)
    (S₂ : ObserverSystem B₂ p hp A)
    (hH : S₁.hecke.mapCocycle = S₂.hecke.mapCocycle)
    (hI : S₁.invariant.map = S₂.invariant.map)
    (h₁₂ : EichlerBoundaryCondition.Refines B₁ B₂)
    (h₂₁ : EichlerBoundaryCondition.Refines B₂ B₁)
    (n : ℕ) (x : RelativeEichlerCohomologyClass B₁) :
    S₂.invariant.lift
        (addHomIterate S₂.hecke.liftClass n
          (RelativeEichlerCohomologyClass.addEquivOfRefines h₁₂ h₂₁ x)) =
      S₁.invariant.lift (addHomIterate S₁.hecke.liftClass n x) := by
  calc
    S₂.invariant.lift
        (addHomIterate S₂.hecke.liftClass n
          (RelativeEichlerCohomologyClass.addEquivOfRefines h₁₂ h₂₁ x))
        =
      S₂.invariant.lift
        (RelativeEichlerCohomologyClass.addEquivOfRefines h₁₂ h₂₁
          (addHomIterate S₁.hecke.liftClass n x)) := by
        rw [← RelativeEichlerHeckeLift.addEquivOfRefines_liftClass_iterate
          h₁₂ h₂₁ S₁.hecke S₂.hecke hH n x]
    _ = S₁.invariant.lift (addHomIterate S₁.hecke.liftClass n x) :=
        ObserverSystem.addEquivOfRefines_lift_eq
          S₁ S₂ hI h₁₂ h₂₁ (addHomIterate S₁.hecke.liftClass n x)

/--
Observable-side finite rollouts agree across mutually refined observer
systems when the observable dynamics is also the same.
-/
theorem addEquivOfRefines_observable_iterate_eq
    {B₁ B₂ : EichlerBoundaryCondition k}
    (S₁ : ObserverSystem B₁ p hp A)
    (S₂ : ObserverSystem B₂ p hp A)
    (hI : S₁.invariant.map = S₂.invariant.map)
    (hobs : S₁.observable = S₂.observable)
    (h₁₂ : EichlerBoundaryCondition.Refines B₁ B₂)
    (h₂₁ : EichlerBoundaryCondition.Refines B₂ B₁)
    (n : ℕ) (x : RelativeEichlerCohomologyClass B₁) :
    addHomIterate S₂.observable n
        (S₂.invariant.lift
          (RelativeEichlerCohomologyClass.addEquivOfRefines h₁₂ h₂₁ x)) =
      addHomIterate S₁.observable n (S₁.invariant.lift x) := by
  calc
    addHomIterate S₂.observable n
        (S₂.invariant.lift
          (RelativeEichlerCohomologyClass.addEquivOfRefines h₁₂ h₂₁ x))
        =
      addHomIterate S₂.observable n (S₁.invariant.lift x) := by
        rw [ObserverSystem.addEquivOfRefines_lift_eq S₁ S₂ hI h₁₂ h₂₁ x]
    _ = addHomIterate S₁.observable n (S₁.invariant.lift x) := by
        rw [hobs]

/--
Combine two observer systems over the meet of their boundary conditions.
The resulting readout is the paired readout and the resulting observable
dynamics is componentwise.
-/
def onInf
    {B₁ B₂ : EichlerBoundaryCondition k}
    {A₁ A₂ : Type*} [AddCommGroup A₁] [AddCommGroup A₂]
    (S₁ : ObserverSystem B₁ p hp A₁)
    (S₂ : ObserverSystem B₂ p hp A₂)
    (hmap : S₁.hecke.mapCocycle = S₂.hecke.mapCocycle) :
    ObserverSystem (EichlerBoundaryCondition.inf B₁ B₂) p hp (A₁ × A₂) where
  hecke := S₁.hecke.onInf S₂.hecke hmap
  invariant := S₁.invariant.pairOnInf S₂.invariant
  observable := prodMapAddHom S₁.observable S₂.observable
  intertwines := by
    intro Ψ
    change
      (S₁.invariant.map (S₁.hecke.mapCocycle Ψ),
          S₂.invariant.map (S₁.hecke.mapCocycle Ψ)) =
        (S₁.observable (S₁.invariant.map Ψ),
          S₂.observable (S₂.invariant.map Ψ))
    ext
    · exact S₁.intertwines Ψ
    · have hΨ : S₁.hecke.mapCocycle Ψ = S₂.hecke.mapCocycle Ψ := by
        rw [hmap]
      rw [hΨ]
      exact S₂.intertwines Ψ

/--
Combine two same-valued observer systems over the join of their boundary
conditions.  The resulting readout is the glued readout.
-/
def onSup
    {B₁ B₂ : EichlerBoundaryCondition k}
    (S₁ : ObserverSystem B₁ p hp A)
    (S₂ : ObserverSystem B₂ p hp A)
    (hH : S₁.hecke.mapCocycle = S₂.hecke.mapCocycle)
    (hI : S₁.invariant.map = S₂.invariant.map)
    (_hobs : S₁.observable = S₂.observable) :
    ObserverSystem (EichlerBoundaryCondition.sup B₁ B₂) p hp A where
  hecke := S₁.hecke.onSup S₂.hecke hH
  invariant := S₁.invariant.glueOnSup S₂.invariant hI
  observable := S₁.observable
  intertwines := by
    intro Ψ
    exact S₁.intertwines Ψ

/-- Finite rollout for a meet-combined observer system, in component form. -/
theorem onInf_iterate_components
    {B₁ B₂ : EichlerBoundaryCondition k}
    {A₁ A₂ : Type*} [AddCommGroup A₁] [AddCommGroup A₂]
    (S₁ : ObserverSystem B₁ p hp A₁)
    (S₂ : ObserverSystem B₂ p hp A₂)
    (hmap : S₁.hecke.mapCocycle = S₂.hecke.mapCocycle)
    (n : ℕ)
    (x : RelativeEichlerCohomologyClass (EichlerBoundaryCondition.inf B₁ B₂)) :
    (S₁.onInf S₂ hmap).invariant.lift
        (addHomIterate (S₁.onInf S₂ hmap).hecke.liftClass n x) =
      (addHomIterate S₁.observable n ((S₁.onInf S₂ hmap).invariant.lift x).1,
        addHomIterate S₂.observable n ((S₁.onInf S₂ hmap).invariant.lift x).2) :=
  RelativeEichlerHeckeLift.pairOnInf_liftClass_onInf_iterate_intertwines_components
    S₁.hecke S₂.hecke hmap S₁.invariant S₂.invariant
    S₁.observable S₂.observable S₁.intertwines S₂.intertwines n x

/-- Finite rollout for a join-combined observer system. -/
theorem onSup_iterate_intertwines
    {B₁ B₂ : EichlerBoundaryCondition k}
    (S₁ : ObserverSystem B₁ p hp A)
    (S₂ : ObserverSystem B₂ p hp A)
    (hH : S₁.hecke.mapCocycle = S₂.hecke.mapCocycle)
    (hI : S₁.invariant.map = S₂.invariant.map)
    (hobs : S₁.observable = S₂.observable)
    (n : ℕ)
    (x : RelativeEichlerCohomologyClass (EichlerBoundaryCondition.sup B₁ B₂)) :
    (S₁.onSup S₂ hH hI hobs).invariant.lift
        (addHomIterate (S₁.onSup S₂ hH hI hobs).hecke.liftClass n x) =
      addHomIterate S₁.observable n
        ((S₁.onSup S₂ hH hI hobs).invariant.lift x) :=
  (S₁.onSup S₂ hH hI hobs).iterate_intertwines n x

end ObserverSystem

/--
A packaged relative integer-eigenobserver system.  This is the spectral
specialization of `ObserverSystem`: the readout dynamics are multiplication
by a fixed integer eigenvalue.
-/
structure EigenObserverSystem
    {k : ℤ} (B : EichlerBoundaryCondition k) (p : ℕ) (hp : 0 < p)
    (A : Type*) [AddCommGroup A] where
  /-- The certified relative Hecke dynamics. -/
  hecke : RelativeEichlerHeckeLift B p hp
  /-- The quotient-compatible readout invariant. -/
  invariant : RelativeEichlerCohomologyInvariant B A
  /-- The integer readout eigenvalue. -/
  eigenvalue : ℤ
  /-- The readout sees cocycle-level Hecke dynamics as integer scaling. -/
  eigenlaw : ∀ Ψ : EichlerCocycle k,
    invariant.map (hecke.mapCocycle Ψ) = eigenvalue • invariant.map Ψ

namespace EigenObserverSystem

variable {k : ℤ} {B : EichlerBoundaryCondition k} {p : ℕ} {hp : 0 < p}
variable {A : Type*} [AddCommGroup A]

/-- View an integer-eigenobserver as a general observer system. -/
def toObserverSystem (S : EigenObserverSystem B p hp A) :
    ObserverSystem B p hp A where
  hecke := S.hecke
  invariant := S.invariant
  observable := zsmulAddHom S.eigenvalue
  intertwines := S.eigenlaw

/-- One-step quotient-level eigenreadout law for a packaged eigenobserver. -/
theorem lift_zsmul
    (S : EigenObserverSystem B p hp A) (x : RelativeEichlerCohomologyClass B) :
    S.invariant.lift (S.hecke.liftClass x) =
      S.eigenvalue • S.invariant.lift x :=
  S.hecke.invariant_liftClass_zsmul
    S.invariant S.eigenvalue S.eigenlaw x

/-- Finite-rollout quotient-level eigenreadout law for a packaged eigenobserver. -/
theorem iterate_zsmul
    (S : EigenObserverSystem B p hp A) (n : ℕ)
    (x : RelativeEichlerCohomologyClass B) :
    S.invariant.lift (addHomIterate S.hecke.liftClass n x) =
      addHomIterate (zsmulAddHom S.eigenvalue) n (S.invariant.lift x) :=
  S.hecke.invariant_liftClass_iterate_zsmul
    S.invariant S.eigenvalue S.eigenlaw n x

/-- Eigenreadout indistinguishability is stable for one packaged Hecke step. -/
theorem lift_eq_of_lift_eq
    (S : EigenObserverSystem B p hp A) {x y : RelativeEichlerCohomologyClass B}
    (hxy : S.invariant.lift x = S.invariant.lift y) :
    S.invariant.lift (S.hecke.liftClass x) =
      S.invariant.lift (S.hecke.liftClass y) :=
  S.hecke.invariant_liftClass_zsmul_eq_of_lift_eq
    S.invariant S.eigenvalue S.eigenlaw hxy

/-- The eigenreadout kernel is stable for one packaged Hecke step. -/
theorem lift_eq_zero_of_lift_eq_zero
    (S : EigenObserverSystem B p hp A) {x : RelativeEichlerCohomologyClass B}
    (hx : S.invariant.lift x = 0) :
    S.invariant.lift (S.hecke.liftClass x) = 0 :=
  S.hecke.invariant_liftClass_zsmul_eq_zero_of_lift_eq_zero
    S.invariant S.eigenvalue S.eigenlaw hx

/-- Eigenreadout indistinguishability is stable for every finite rollout. -/
theorem iterate_eq_of_lift_eq
    (S : EigenObserverSystem B p hp A) (n : ℕ)
    {x y : RelativeEichlerCohomologyClass B}
    (hxy : S.invariant.lift x = S.invariant.lift y) :
    S.invariant.lift (addHomIterate S.hecke.liftClass n x) =
      S.invariant.lift (addHomIterate S.hecke.liftClass n y) :=
  S.toObserverSystem.iterate_eq_of_lift_eq n hxy

/-- The eigenreadout kernel is stable for every finite rollout. -/
theorem iterate_eq_zero_of_lift_eq_zero
    (S : EigenObserverSystem B p hp A) (n : ℕ)
    {x : RelativeEichlerCohomologyClass B}
    (hx : S.invariant.lift x = 0) :
    S.invariant.lift (addHomIterate S.hecke.liftClass n x) = 0 :=
  S.toObserverSystem.iterate_eq_zero_of_lift_eq_zero n hx

/--
Restrict a packaged integer-eigenobserver along a boundary refinement.
The pulled-back readout has the same integer eigenvalue.
-/
def restrictOfRefines
    {B₁ B₂ : EichlerBoundaryCondition k}
    (S : EigenObserverSystem B₂ p hp A)
    (hB : EichlerBoundaryCondition.Refines B₁ B₂)
    (H₁ : RelativeEichlerHeckeLift B₁ p hp)
    (hmap : H₁.mapCocycle = S.hecke.mapCocycle) :
    EigenObserverSystem B₁ p hp A where
  hecke := H₁
  invariant := S.invariant.restrictOfRefines hB
  eigenvalue := S.eigenvalue
  eigenlaw := by
    intro Ψ
    change S.invariant.map (H₁.mapCocycle Ψ) =
      S.eigenvalue • S.invariant.map Ψ
    rw [hmap]
    exact S.eigenlaw Ψ

/--
The readout of a restricted eigenobserver is the original readout after the
canonical refinement map on relative cohomology classes.
-/
theorem restrictOfRefines_lift_eq_lift_mapOfRefines
    {B₁ B₂ : EichlerBoundaryCondition k}
    (S : EigenObserverSystem B₂ p hp A)
    (hB : EichlerBoundaryCondition.Refines B₁ B₂)
    (H₁ : RelativeEichlerHeckeLift B₁ p hp)
    (hmap : H₁.mapCocycle = S.hecke.mapCocycle)
    (x : RelativeEichlerCohomologyClass B₁) :
    (S.restrictOfRefines hB H₁ hmap).invariant.lift x =
      S.invariant.lift (RelativeEichlerCohomologyClass.mapOfRefines hB x) :=
  S.invariant.restrictOfRefines_lift_eq_lift_mapOfRefines hB x

/--
The same restricted-eigenobserver readout law, stated using the quotient
equivalence induced by mutual boundary-condition refinement.
-/
theorem restrictOfRefines_lift_eq_lift_addEquivOfRefines
    {B₁ B₂ : EichlerBoundaryCondition k}
    (S : EigenObserverSystem B₂ p hp A)
    (h₁₂ : EichlerBoundaryCondition.Refines B₁ B₂)
    (h₂₁ : EichlerBoundaryCondition.Refines B₂ B₁)
    (H₁ : RelativeEichlerHeckeLift B₁ p hp)
    (hmap : H₁.mapCocycle = S.hecke.mapCocycle)
    (x : RelativeEichlerCohomologyClass B₁) :
    (S.restrictOfRefines h₁₂ H₁ hmap).invariant.lift x =
      S.invariant.lift
        (RelativeEichlerCohomologyClass.addEquivOfRefines h₁₂ h₂₁ x) :=
  S.restrictOfRefines_lift_eq_lift_mapOfRefines h₁₂ H₁ hmap x

/--
Finite-rollout integer-eigenreadout dynamics survives restriction along a
boundary refinement.
-/
theorem restrictOfRefines_iterate_zsmul
    {B₁ B₂ : EichlerBoundaryCondition k}
    (S : EigenObserverSystem B₂ p hp A)
    (hB : EichlerBoundaryCondition.Refines B₁ B₂)
    (H₁ : RelativeEichlerHeckeLift B₁ p hp)
    (hmap : H₁.mapCocycle = S.hecke.mapCocycle)
    (n : ℕ) (x : RelativeEichlerCohomologyClass B₁) :
    (S.restrictOfRefines hB H₁ hmap).invariant.lift
        (addHomIterate H₁.liftClass n x) =
      addHomIterate (zsmulAddHom S.eigenvalue) n
        ((S.restrictOfRefines hB H₁ hmap).invariant.lift x) :=
  (S.restrictOfRefines hB H₁ hmap).iterate_zsmul n x

/--
Fine-boundary rollout followed by the restricted eigenreadout agrees with
coarse-boundary rollout after applying the refinement map.
-/
theorem restrictOfRefines_lift_iterate_eq_lift_mapOfRefines_iterate
    {B₁ B₂ : EichlerBoundaryCondition k}
    (S : EigenObserverSystem B₂ p hp A)
    (hB : EichlerBoundaryCondition.Refines B₁ B₂)
    (H₁ : RelativeEichlerHeckeLift B₁ p hp)
    (hmap : H₁.mapCocycle = S.hecke.mapCocycle)
    (n : ℕ) (x : RelativeEichlerCohomologyClass B₁) :
    (S.restrictOfRefines hB H₁ hmap).invariant.lift
        (addHomIterate H₁.liftClass n x) =
      S.invariant.lift
        (addHomIterate S.hecke.liftClass n
          (RelativeEichlerCohomologyClass.mapOfRefines hB x)) := by
  calc
    (S.restrictOfRefines hB H₁ hmap).invariant.lift
        (addHomIterate H₁.liftClass n x)
        =
      S.invariant.lift
        (RelativeEichlerCohomologyClass.mapOfRefines hB
          (addHomIterate H₁.liftClass n x)) :=
        S.restrictOfRefines_lift_eq_lift_mapOfRefines
          hB H₁ hmap (addHomIterate H₁.liftClass n x)
    _ =
      S.invariant.lift
        (addHomIterate S.hecke.liftClass n
          (RelativeEichlerCohomologyClass.mapOfRefines hB x)) := by
        rw [RelativeEichlerHeckeLift.mapOfRefines_liftClass_iterate
          hB H₁ S.hecke hmap n x]

/--
Fine-boundary rollout followed by the restricted eigenreadout agrees with
coarse-boundary rollout after applying the mutual-refinement quotient
equivalence.
-/
theorem restrictOfRefines_lift_iterate_eq_lift_addEquivOfRefines_iterate
    {B₁ B₂ : EichlerBoundaryCondition k}
    (S : EigenObserverSystem B₂ p hp A)
    (h₁₂ : EichlerBoundaryCondition.Refines B₁ B₂)
    (h₂₁ : EichlerBoundaryCondition.Refines B₂ B₁)
    (H₁ : RelativeEichlerHeckeLift B₁ p hp)
    (hmap : H₁.mapCocycle = S.hecke.mapCocycle)
    (n : ℕ) (x : RelativeEichlerCohomologyClass B₁) :
    (S.restrictOfRefines h₁₂ H₁ hmap).invariant.lift
        (addHomIterate H₁.liftClass n x) =
      S.invariant.lift
        (addHomIterate S.hecke.liftClass n
          (RelativeEichlerCohomologyClass.addEquivOfRefines h₁₂ h₂₁ x)) :=
  S.restrictOfRefines_lift_iterate_eq_lift_mapOfRefines_iterate
    h₁₂ H₁ hmap n x

/--
Eigenobserver readouts are invariant under the quotient equivalence induced
by mutual boundary-condition refinement, when the eigenobservers have the
same cocycle-level readout.
-/
theorem addEquivOfRefines_lift_eq
    {B₁ B₂ : EichlerBoundaryCondition k}
    (S₁ : EigenObserverSystem B₁ p hp A)
    (S₂ : EigenObserverSystem B₂ p hp A)
    (hI : S₁.invariant.map = S₂.invariant.map)
    (h₁₂ : EichlerBoundaryCondition.Refines B₁ B₂)
    (h₂₁ : EichlerBoundaryCondition.Refines B₂ B₁)
    (x : RelativeEichlerCohomologyClass B₁) :
    S₂.invariant.lift
        (RelativeEichlerCohomologyClass.addEquivOfRefines h₁₂ h₂₁ x) =
      S₁.invariant.lift x :=
  RelativeEichlerCohomologyInvariant.addEquivOfRefines_lift_eq
    S₁.invariant S₂.invariant hI h₁₂ h₂₁ x

/--
Finite Hecke rollouts are eigenreadout-equivalent across mutually refined
eigenobserver systems with the same cocycle-level Hecke map and readout.
-/
theorem addEquivOfRefines_lift_iterate_eq
    {B₁ B₂ : EichlerBoundaryCondition k}
    (S₁ : EigenObserverSystem B₁ p hp A)
    (S₂ : EigenObserverSystem B₂ p hp A)
    (hH : S₁.hecke.mapCocycle = S₂.hecke.mapCocycle)
    (hI : S₁.invariant.map = S₂.invariant.map)
    (h₁₂ : EichlerBoundaryCondition.Refines B₁ B₂)
    (h₂₁ : EichlerBoundaryCondition.Refines B₂ B₁)
    (n : ℕ) (x : RelativeEichlerCohomologyClass B₁) :
    S₂.invariant.lift
        (addHomIterate S₂.hecke.liftClass n
          (RelativeEichlerCohomologyClass.addEquivOfRefines h₁₂ h₂₁ x)) =
      S₁.invariant.lift (addHomIterate S₁.hecke.liftClass n x) := by
  calc
    S₂.invariant.lift
        (addHomIterate S₂.hecke.liftClass n
          (RelativeEichlerCohomologyClass.addEquivOfRefines h₁₂ h₂₁ x))
        =
      S₂.invariant.lift
        (RelativeEichlerCohomologyClass.addEquivOfRefines h₁₂ h₂₁
          (addHomIterate S₁.hecke.liftClass n x)) := by
        rw [← RelativeEichlerHeckeLift.addEquivOfRefines_liftClass_iterate
          h₁₂ h₂₁ S₁.hecke S₂.hecke hH n x]
    _ = S₁.invariant.lift (addHomIterate S₁.hecke.liftClass n x) :=
        EigenObserverSystem.addEquivOfRefines_lift_eq
          S₁ S₂ hI h₁₂ h₂₁ (addHomIterate S₁.hecke.liftClass n x)

/--
Spectral-side finite rollouts agree across mutually refined eigenobserver
systems when the integer eigenvalue is also the same.
-/
theorem addEquivOfRefines_zsmul_iterate_eq
    {B₁ B₂ : EichlerBoundaryCondition k}
    (S₁ : EigenObserverSystem B₁ p hp A)
    (S₂ : EigenObserverSystem B₂ p hp A)
    (hI : S₁.invariant.map = S₂.invariant.map)
    (heigen_eq : S₂.eigenvalue = S₁.eigenvalue)
    (h₁₂ : EichlerBoundaryCondition.Refines B₁ B₂)
    (h₂₁ : EichlerBoundaryCondition.Refines B₂ B₁)
    (n : ℕ) (x : RelativeEichlerCohomologyClass B₁) :
    addHomIterate (zsmulAddHom S₂.eigenvalue) n
        (S₂.invariant.lift
          (RelativeEichlerCohomologyClass.addEquivOfRefines h₁₂ h₂₁ x)) =
      addHomIterate (zsmulAddHom S₁.eigenvalue) n (S₁.invariant.lift x) := by
  calc
    addHomIterate (zsmulAddHom S₂.eigenvalue) n
        (S₂.invariant.lift
          (RelativeEichlerCohomologyClass.addEquivOfRefines h₁₂ h₂₁ x))
        =
      addHomIterate (zsmulAddHom S₂.eigenvalue) n (S₁.invariant.lift x) := by
        rw [EigenObserverSystem.addEquivOfRefines_lift_eq S₁ S₂ hI h₁₂ h₂₁ x]
    _ = addHomIterate (zsmulAddHom S₁.eigenvalue) n (S₁.invariant.lift x) := by
        rw [heigen_eq]

/--
Combine two integer-eigenobserver systems over the meet of their boundary
conditions, when they use the same cocycle-level Hecke lift and the same
integer eigenvalue.
-/
def onInf
    {B₁ B₂ : EichlerBoundaryCondition k}
    {A₁ A₂ : Type*} [AddCommGroup A₁] [AddCommGroup A₂]
    (S₁ : EigenObserverSystem B₁ p hp A₁)
    (S₂ : EigenObserverSystem B₂ p hp A₂)
    (hmap : S₁.hecke.mapCocycle = S₂.hecke.mapCocycle)
    (heigen_eq : S₂.eigenvalue = S₁.eigenvalue) :
    EigenObserverSystem (EichlerBoundaryCondition.inf B₁ B₂) p hp (A₁ × A₂) where
  hecke := S₁.hecke.onInf S₂.hecke hmap
  invariant := S₁.invariant.pairOnInf S₂.invariant
  eigenvalue := S₁.eigenvalue
  eigenlaw := by
    intro Ψ
    change
      (S₁.invariant.map (S₁.hecke.mapCocycle Ψ),
          S₂.invariant.map (S₁.hecke.mapCocycle Ψ)) =
        S₁.eigenvalue • (S₁.invariant.map Ψ, S₂.invariant.map Ψ)
    ext
    · exact S₁.eigenlaw Ψ
    · calc
        S₂.invariant.map (S₁.hecke.mapCocycle Ψ)
            = S₂.invariant.map (S₂.hecke.mapCocycle Ψ) := by
              rw [hmap]
        _ = S₂.eigenvalue • S₂.invariant.map Ψ := S₂.eigenlaw Ψ
        _ = S₁.eigenvalue • S₂.invariant.map Ψ := by rw [heigen_eq]

/--
Combine two same-valued integer-eigenobserver systems over the join of their
boundary conditions.
-/
def onSup
    {B₁ B₂ : EichlerBoundaryCondition k}
    (S₁ : EigenObserverSystem B₁ p hp A)
    (S₂ : EigenObserverSystem B₂ p hp A)
    (hH : S₁.hecke.mapCocycle = S₂.hecke.mapCocycle)
    (hI : S₁.invariant.map = S₂.invariant.map)
    (_heigen_eq : S₂.eigenvalue = S₁.eigenvalue) :
    EigenObserverSystem (EichlerBoundaryCondition.sup B₁ B₂) p hp A where
  hecke := S₁.hecke.onSup S₂.hecke hH
  invariant := S₁.invariant.glueOnSup S₂.invariant hI
  eigenvalue := S₁.eigenvalue
  eigenlaw := by
    intro Ψ
    exact S₁.eigenlaw Ψ

/--
Finite rollout for a meet-combined eigenobserver system, in component form.
Both components evolve by the shared integer eigenvalue.
-/
theorem onInf_iterate_zsmul_components
    {B₁ B₂ : EichlerBoundaryCondition k}
    {A₁ A₂ : Type*} [AddCommGroup A₁] [AddCommGroup A₂]
    (S₁ : EigenObserverSystem B₁ p hp A₁)
    (S₂ : EigenObserverSystem B₂ p hp A₂)
    (hmap : S₁.hecke.mapCocycle = S₂.hecke.mapCocycle)
    (heigen_eq : S₂.eigenvalue = S₁.eigenvalue)
    (m : ℕ)
    (x : RelativeEichlerCohomologyClass (EichlerBoundaryCondition.inf B₁ B₂)) :
    (S₁.onInf S₂ hmap heigen_eq).invariant.lift
        (addHomIterate (S₁.onInf S₂ hmap heigen_eq).hecke.liftClass m x) =
      (addHomIterate (zsmulAddHom S₁.eigenvalue : A₁ →+ A₁) m
          ((S₁.onInf S₂ hmap heigen_eq).invariant.lift x).1,
        addHomIterate (zsmulAddHom S₁.eigenvalue : A₂ →+ A₂) m
          ((S₁.onInf S₂ hmap heigen_eq).invariant.lift x).2) := by
  calc
    (S₁.onInf S₂ hmap heigen_eq).invariant.lift
        (addHomIterate (S₁.onInf S₂ hmap heigen_eq).hecke.liftClass m x)
        = addHomIterate
            (zsmulAddHom S₁.eigenvalue : A₁ × A₂ →+ A₁ × A₂)
            m ((S₁.onInf S₂ hmap heigen_eq).invariant.lift x) :=
          (S₁.onInf S₂ hmap heigen_eq).iterate_zsmul m x
    _ = (addHomIterate (zsmulAddHom S₁.eigenvalue : A₁ →+ A₁) m
            ((S₁.onInf S₂ hmap heigen_eq).invariant.lift x).1,
          addHomIterate (zsmulAddHom S₁.eigenvalue : A₂ →+ A₂) m
            ((S₁.onInf S₂ hmap heigen_eq).invariant.lift x).2) :=
          zsmulAddHom_prod_iterate_apply S₁.eigenvalue m
            ((S₁.onInf S₂ hmap heigen_eq).invariant.lift x)

/-- Finite rollout for a join-combined eigenobserver system. -/
theorem onSup_iterate_zsmul
    {B₁ B₂ : EichlerBoundaryCondition k}
    (S₁ : EigenObserverSystem B₁ p hp A)
    (S₂ : EigenObserverSystem B₂ p hp A)
    (hH : S₁.hecke.mapCocycle = S₂.hecke.mapCocycle)
    (hI : S₁.invariant.map = S₂.invariant.map)
    (heigen_eq : S₂.eigenvalue = S₁.eigenvalue)
    (m : ℕ)
    (x : RelativeEichlerCohomologyClass (EichlerBoundaryCondition.sup B₁ B₂)) :
    (S₁.onSup S₂ hH hI heigen_eq).invariant.lift
        (addHomIterate (S₁.onSup S₂ hH hI heigen_eq).hecke.liftClass m x) =
      addHomIterate (zsmulAddHom S₁.eigenvalue) m
        ((S₁.onSup S₂ hH hI heigen_eq).invariant.lift x) :=
  (S₁.onSup S₂ hH hI heigen_eq).iterate_zsmul m x

end EigenObserverSystem

end RelativeEichlerHeckeLift

namespace EichlerHeckeLift

variable {k : ℤ} {p : ℕ} {hp : 0 < p}

/--
An absolute Hecke lift is a relative Hecke lift for the unrestricted boundary
condition.
-/
def toRelativeAll
    (H : EichlerHeckeLift k p hp) :
    RelativeEichlerHeckeLift (EichlerBoundaryCondition.all k) p hp where
  mapCocycle := H.mapCocycle
  hecke_cocycle := H.hecke_cocycle
  boundary_compatible := by
    intro Ψ Φ carrier _hallowed hcarrier
    exact ⟨trivial, H.boundary_compatible Ψ Φ carrier hcarrier⟩

@[simp]
theorem toRelativeAll_mapCocycle
    (H : EichlerHeckeLift k p hp) :
    H.toRelativeAll.mapCocycle = H.mapCocycle :=
  rfl

/--
The absolute descended Hecke endomorphism agrees with the unrestricted
relative descended Hecke endomorphism after forgetting to absolute cohomology.
-/
theorem toAbsolute_liftClass_toRelativeAll
    (H : EichlerHeckeLift k p hp)
    (x : RelativeEichlerCohomologyClass (EichlerBoundaryCondition.all k)) :
    RelativeEichlerCohomologyClass.toAbsolute (EichlerBoundaryCondition.all k)
        (H.toRelativeAll.liftClass x) =
      H.liftClass
        (RelativeEichlerCohomologyClass.toAbsolute
          (EichlerBoundaryCondition.all k) x) := by
  refine Quotient.inductionOn x ?_
  intro Ψ
  rfl

/--
Equivalence form of `toAbsolute_liftClass_toRelativeAll`: the additive
equivalence between the unrestricted relative quotient and the absolute
quotient conjugates the two descended Hecke endomorphisms.
-/
theorem allAddEquivAbsolute_liftClass_toRelativeAll
    (H : EichlerHeckeLift k p hp)
    (x : RelativeEichlerCohomologyClass (EichlerBoundaryCondition.all k)) :
    RelativeEichlerCohomologyClass.allAddEquivAbsolute k
        (H.toRelativeAll.liftClass x) =
      H.liftClass
        (RelativeEichlerCohomologyClass.allAddEquivAbsolute k x) :=
  H.toAbsolute_liftClass_toRelativeAll x

/--
Inverse-equivalence form: transporting an absolute Hecke class into the
unrestricted relative quotient agrees with applying the unrestricted relative
Hecke lift after transport.
-/
theorem ofAbsoluteAll_liftClass
    (H : EichlerHeckeLift k p hp) (x : EichlerCohomologyClass k) :
    RelativeEichlerCohomologyClass.ofAbsoluteAll k (H.liftClass x) =
      H.toRelativeAll.liftClass
        (RelativeEichlerCohomologyClass.ofAbsoluteAll k x) := by
  refine Quotient.inductionOn x ?_
  intro Ψ
  rfl

end EichlerHeckeLift

/-- Pair realization for the source form and its Hecke transform. -/
structure EichlerRealizationPair
    (p : ℕ) (hp : 0 < p) (k : ℤ) (f : ℍ → ℂ)
    (Ψ_f Ψ_Tpf : EichlerCocycle k) : Prop where
  source : IsEichlerPeriodCocycle k f Ψ_f
  target : IsEichlerPeriodCocycle k (heckeOp p hp k f) Ψ_Tpf
  hecke_cocycle :
    ∀ γ : SL(2, ℤ), Ψ_Tpf.c γ = heckeCochainOp p hp k Ψ_f γ

theorem EichlerRealizationPair.source_class_zero
    (p : ℕ) (hp : 0 < p) (k : ℤ) (f : ℍ → ℂ)
    (Ψ_f Ψ_Tpf : EichlerCocycle k)
    (hpair : EichlerRealizationPair p hp k f Ψ_f Ψ_Tpf) :
    EichlerCohomologyClass.of Ψ_f = 0 :=
  IsEichlerPeriodCocycle_iff_class_zero.mp hpair.source

theorem EichlerRealizationPair.target_class_zero
    (p : ℕ) (hp : 0 < p) (k : ℤ) (f : ℍ → ℂ)
    (Ψ_f Ψ_Tpf : EichlerCocycle k)
    (hpair : EichlerRealizationPair p hp k f Ψ_f Ψ_Tpf) :
    EichlerCohomologyClass.of Ψ_Tpf = 0 :=
  IsEichlerPeriodCocycle_iff_class_zero.mp hpair.target

theorem EichlerCohomologyInvariant.map_realizationPair_source_zero
    {A : Type*} [AddCommGroup A]
    (I : EichlerCohomologyInvariant k A)
    (p : ℕ) (hp : 0 < p) (f : ℍ → ℂ)
    (Ψ_f Ψ_Tpf : EichlerCocycle k)
    (hpair : EichlerRealizationPair p hp k f Ψ_f Ψ_Tpf) :
    I.lift (EichlerCohomologyClass.of Ψ_f) = 0 :=
  I.map_realized_zero hpair.source

theorem EichlerCohomologyInvariant.map_realizationPair_target_zero
    {A : Type*} [AddCommGroup A]
    (I : EichlerCohomologyInvariant k A)
    (p : ℕ) (hp : 0 < p) (f : ℍ → ℂ)
    (Ψ_f Ψ_Tpf : EichlerCocycle k)
    (hpair : EichlerRealizationPair p hp k f Ψ_f Ψ_Tpf) :
    I.lift (EichlerCohomologyClass.of Ψ_Tpf) = 0 :=
  I.map_realized_zero hpair.target

/--
Realized Hecke targets respect source cohomology, provided the source boundary
carrier is in the slash-commuting class needed by the coefficient Hecke action.
-/
theorem EichlerRealizationPair.targets_cohomologous_of_source_boundary
    (p : ℕ) (hp : 0 < p) (k : ℤ)
    {f g : ℍ → ℂ} {Ψ Φ ΨT ΦT : EichlerCocycle k}
    (hpairΨ : EichlerRealizationPair p hp k f Ψ ΨT)
    (hpairΦ : EichlerRealizationPair p hp k g Φ ΦT)
    (carrier : ℍ → ℂ)
    (hcarrier : Ψ - Φ = boundaryEichlerCocycle k carrier)
    (hcomm : ∀ γ : SL(2, ℤ),
      heckeOp p hp k (carrier ∣[2 - k] γ) =
        (heckeOp p hp k carrier) ∣[2 - k] γ) :
    EichlerCohomologous ΨT ΦT :=
  EichlerCohomologous_of_heckeCochainOp_eq_of_boundary_slash_commute
    p hp k carrier hpairΨ.hecke_cocycle hpairΦ.hecke_cocycle hcarrier hcomm

/--
Realized Hecke targets descend to source cohomology classes under the named
boundary-class compatibility interface.
-/
theorem EichlerRealizationPair.targets_cohomologous_of_source_cohomologous
    (p : ℕ) (hp : 0 < p) (k : ℤ)
    {f g : ℍ → ℂ} {Ψ Φ ΨT ΦT : EichlerCocycle k}
    (hpairΨ : EichlerRealizationPair p hp k f Ψ ΨT)
    (hpairΦ : EichlerRealizationPair p hp k g Φ ΦT)
    (hcoh : EichlerCohomologous Ψ Φ)
    (hcompat : BoundaryClassHeckeSlashCompatible p hp k Ψ Φ) :
    EichlerCohomologous ΨT ΦT := by
  rcases hcoh with ⟨carrier, hcarrier⟩
  exact hpairΨ.targets_cohomologous_of_source_boundary
    p hp k hpairΦ carrier hcarrier (hcompat carrier hcarrier)

/--
Class-equality form of the previous theorem: under the boundary-class
compatibility interface, realized Hecke targets are equal in Eichler
cohomology whenever their source cocycles are cohomologous.
-/
theorem EichlerRealizationPair.target_class_eq_of_source_cohomologous
    (p : ℕ) (hp : 0 < p) (k : ℤ)
    {f g : ℍ → ℂ} {Ψ Φ ΨT ΦT : EichlerCocycle k}
    (hpairΨ : EichlerRealizationPair p hp k f Ψ ΨT)
    (hpairΦ : EichlerRealizationPair p hp k g Φ ΦT)
    (hcoh : EichlerCohomologous Ψ Φ)
    (hcompat : BoundaryClassHeckeSlashCompatible p hp k Ψ Φ) :
    EichlerCohomologyClass.of ΨT = EichlerCohomologyClass.of ΦT :=
  EichlerCohomologyClass.of_eq_of_cohomologous
    (EichlerRealizationPair.targets_cohomologous_of_source_cohomologous
      p hp k hpairΨ hpairΦ hcoh hcompat)

/--
Pure quotient-language form: equality of source classes descends to equality
of realized Hecke target classes, subject to the named boundary-class
compatibility interface for the chosen representatives.
-/
theorem EichlerRealizationPair.target_class_eq_of_source_class_eq
    (p : ℕ) (hp : 0 < p) (k : ℤ)
    {f g : ℍ → ℂ} {Ψ Φ ΨT ΦT : EichlerCocycle k}
    (hpairΨ : EichlerRealizationPair p hp k f Ψ ΨT)
    (hpairΦ : EichlerRealizationPair p hp k g Φ ΦT)
    (hclass : EichlerCohomologyClass.of Ψ = EichlerCohomologyClass.of Φ)
    (hcompat : BoundaryClassHeckeSlashCompatible p hp k Ψ Φ) :
    EichlerCohomologyClass.of ΨT = EichlerCohomologyClass.of ΦT :=
  EichlerRealizationPair.target_class_eq_of_source_cohomologous
    p hp k hpairΨ hpairΦ
      (EichlerCohomologyClass.cohomologous_of_of_eq hclass) hcompat

/--
Relative version of `targets_cohomologous_of_source_boundary`: if the source
difference is an allowed boundary and its Hecke transform remains allowed,
then realized Hecke targets are relatively cohomologous.
-/
theorem EichlerRealizationPair.targets_relative_cohomologous_of_source_boundary
    {k : ℤ} (B : EichlerBoundaryCondition k)
    (p : ℕ) (hp : 0 < p)
    {f g : ℍ → ℂ} {Ψ Φ ΨT ΦT : EichlerCocycle k}
    (hpairΨ : EichlerRealizationPair p hp k f Ψ ΨT)
    (hpairΦ : EichlerRealizationPair p hp k g Φ ΦT)
    (carrier : ℍ → ℂ)
    (hcarrier : Ψ - Φ = boundaryEichlerCocycle k carrier)
    (_hallowed : B.allowed carrier)
    (hallowedT : B.allowed (heckeOp p hp k carrier))
    (hcomm : BoundaryCarrierHeckeSlashCompatible p hp k carrier) :
    RelativeEichlerCohomologous B ΨT ΦT :=
  RelativeEichlerCohomologous_of_heckeCochainOp_eq_of_allowed_boundary
    B p hp carrier hpairΨ.hecke_cocycle hpairΦ.hecke_cocycle
      hcarrier hallowedT hcomm

/--
Relative cohomology descends through realized Hecke targets whenever every
allowed source-boundary carrier is stable under the Hecke boundary operation.
-/
theorem EichlerRealizationPair.targets_relative_cohomologous_of_source_relative
    {k : ℤ} (B : EichlerBoundaryCondition k)
    (p : ℕ) (hp : 0 < p)
    {f g : ℍ → ℂ} {Ψ Φ ΨT ΦT : EichlerCocycle k}
    (hpairΨ : EichlerRealizationPair p hp k f Ψ ΨT)
    (hpairΦ : EichlerRealizationPair p hp k g Φ ΦT)
    (hrel : RelativeEichlerCohomologous B Ψ Φ)
    (hcompat : RelativeBoundaryClassHeckeCompatible B p hp Ψ Φ) :
    RelativeEichlerCohomologous B ΨT ΦT := by
  rcases hrel with ⟨carrier, hallowed, hcarrier⟩
  rcases hcompat carrier hallowed hcarrier with ⟨hallowedT, hcomm⟩
  exact EichlerRealizationPair.targets_relative_cohomologous_of_source_boundary
    B p hp hpairΨ hpairΦ carrier hcarrier hallowed hallowedT hcomm

/--
Class-equality form of relative Hecke descent for realized targets.
-/
theorem EichlerRealizationPair.target_relative_class_eq_of_source_relative
    {k : ℤ} (B : EichlerBoundaryCondition k)
    (p : ℕ) (hp : 0 < p)
    {f g : ℍ → ℂ} {Ψ Φ ΨT ΦT : EichlerCocycle k}
    (hpairΨ : EichlerRealizationPair p hp k f Ψ ΨT)
    (hpairΦ : EichlerRealizationPair p hp k g Φ ΦT)
    (hrel : RelativeEichlerCohomologous B Ψ Φ)
    (hcompat : RelativeBoundaryClassHeckeCompatible B p hp Ψ Φ) :
    RelativeEichlerCohomologyClass.of (B := B) ΨT =
      RelativeEichlerCohomologyClass.of (B := B) ΦT :=
  RelativeEichlerCohomologyClass.of_eq_of_relative
    (EichlerRealizationPair.targets_relative_cohomologous_of_source_relative
      B p hp hpairΨ hpairΦ hrel hcompat)

/--
Pure quotient-language form: equality of source relative classes descends to
equality of realized Hecke target relative classes under the relative
boundary-class compatibility interface.
-/
theorem EichlerRealizationPair.target_relative_class_eq_of_source_relative_class_eq
    {k : ℤ} (B : EichlerBoundaryCondition k)
    (p : ℕ) (hp : 0 < p)
    {f g : ℍ → ℂ} {Ψ Φ ΨT ΦT : EichlerCocycle k}
    (hpairΨ : EichlerRealizationPair p hp k f Ψ ΨT)
    (hpairΦ : EichlerRealizationPair p hp k g Φ ΦT)
    (hclass :
      RelativeEichlerCohomologyClass.of (B := B) Ψ =
        RelativeEichlerCohomologyClass.of (B := B) Φ)
    (hcompat : RelativeBoundaryClassHeckeCompatible B p hp Ψ Φ) :
    RelativeEichlerCohomologyClass.of (B := B) ΨT =
      RelativeEichlerCohomologyClass.of (B := B) ΦT :=
  EichlerRealizationPair.target_relative_class_eq_of_source_relative
    B p hp hpairΨ hpairΦ
      (RelativeEichlerCohomologyClass.relative_of_of_eq hclass) hcompat

/--
If an Eichler realization pair supplies the analytic Hecke-cochain equality,
then the raw Hecke cochain automatically satisfies the Eichler cocycle law.
-/
theorem heckeCochainOp_cocycle_of_realizationPair
    (p : ℕ) (hp : 0 < p) (k : ℤ) (f : ℍ → ℂ)
    (Ψ_f Ψ_Tpf : EichlerCocycle k)
    (hpair : EichlerRealizationPair p hp k f Ψ_f Ψ_Tpf) :
    ∀ γ δ : SL(2, ℤ),
      heckeCochainOp p hp k Ψ_f (γ * δ) =
        heckeCochainOp p hp k Ψ_f γ ∣[2 - k] δ
          + heckeCochainOp p hp k Ψ_f δ := by
  intro γ δ
  calc
    heckeCochainOp p hp k Ψ_f (γ * δ)
        = Ψ_Tpf.c (γ * δ) := by
            rw [hpair.hecke_cocycle (γ * δ)]
    _ = Ψ_Tpf.c γ ∣[2 - k] δ + Ψ_Tpf.c δ :=
        Ψ_Tpf.cocycle γ δ
    _ = heckeCochainOp p hp k Ψ_f γ ∣[2 - k] δ
          + heckeCochainOp p hp k Ψ_f δ := by
        rw [hpair.hecke_cocycle γ, hpair.hecke_cocycle δ]

/--
The realized Hecke cochain packaged as an `EichlerCocycle`.
This construction is intentionally dependent on `EichlerRealizationPair`:
the raw pointwise Hecke cochain is not asserted to preserve arbitrary
cocycles without the analytic Manin/Eichler input.
-/
noncomputable def heckeCochainOpCocycleOfRealizationPair
    (p : ℕ) (hp : 0 < p) (k : ℤ) (f : ℍ → ℂ)
    (Ψ_f Ψ_Tpf : EichlerCocycle k)
    (hpair : EichlerRealizationPair p hp k f Ψ_f Ψ_Tpf) :
    EichlerCocycle k where
  c := heckeCochainOp p hp k Ψ_f
  cocycle := heckeCochainOp_cocycle_of_realizationPair p hp k f Ψ_f Ψ_Tpf hpair

/-- The realized Hecke cochain cocycle is exactly the target Eichler cocycle. -/
theorem heckeCochainOpCocycleOfRealizationPair_eq_target
    (p : ℕ) (hp : 0 < p) (k : ℤ) (f : ℍ → ℂ)
    (Ψ_f Ψ_Tpf : EichlerCocycle k)
    (hpair : EichlerRealizationPair p hp k f Ψ_f Ψ_Tpf) :
    heckeCochainOpCocycleOfRealizationPair p hp k f Ψ_f Ψ_Tpf hpair = Ψ_Tpf := by
  ext γ τ
  exact congrFun (hpair.hecke_cocycle γ).symm τ

/--
Build the Hecke/Eichler realization interface from concrete algebraic
`EichlerData` packages, assuming only the analytic Manin/Eichler
Hecke-cochain equality.
-/
theorem eichlerRealizationPair_of_eichlerData
    (p : ℕ) (hp : 0 < p) {k : ℕ}
    (data dataT : EichlerIntegral.EichlerData k)
    (hhecke : ∀ γ : SL(2, ℤ),
      (eichlerDataCocycle dataT).c γ =
        heckeCochainOp p hp (k : ℤ) (eichlerDataCocycle data) γ) :
    EichlerRealizationPair p hp (k : ℤ) data.f
      (eichlerDataCocycle data) (eichlerDataCocycle dataT) where
  source := eichlerDataCocycle_isEichlerPeriodCocycle data
  target := eichlerDataCocycle_isEichlerPeriodCocycle dataT
  hecke_cocycle := hhecke

/-- **Hecke action on Eichler cocycles** (interface theorem).

    Let `f` be a weight-`k` cusp form with period-polynomial cocycle
    `Ψ_f : EichlerCocycle k` and let `Ψ_{T_p f}` be the cocycle of
    `T_p f`. Then there is an explicit polynomial-coefficient relation

        Ψ_{T_p f}(γ)(τ) = (T_p · Ψ_f)(γ)(τ)

    where `T_p` acts on the cochain in weight `2 - k` (note the dual
    weight: Eichler cocycles live in weight `2 − k`, not `k`).

    **Statement here** is the bare equality, with the Hecke-on-cochain
    action defined inline via the same `p^{k-1} · ... + (1/p) Σ ...`
    formula. The full theorem is the *existence* of cocycle realizations
    of `f` and `T_p f` for which this equality holds; here we phrase it
    as: "given any pair of cocycles related by Eichler integration, the
    Hecke action lifts."

    **Proof outline** (Eichler–Shimura; Manin 1972): differentiate the
    Hecke formula `T_p f = p^{k-1} f(p·) + (1/p) Σ f((·+a)/p)` term by
    term `(k-1)` times, then integrate from `τ` to `i∞`. Track how each
    integral transforms under `γ ∈ SL(2, ℤ)` and use the coset
    decomposition from `heckeOp_slash_commute_of_modular_prime`.

    **External mathematical input**: (a) the Eichler integral as a concrete
    operator (sibling file), (b) the differentiation-and-integration
    bookkeeping that connects `(τ-z)^{k-2}` kernels of `f` and `T_p f`.
    The prime Hecke coset/slash decomposition is formalized above.

    **Important**: the bare equality `Ψ_Tpf.c γ = (T_p · Ψ_f).c γ` requires
    `Ψ_f` and `Ψ_Tpf` to be the period polynomials of *specific* cusp forms
    `f` and `T_p f`, not arbitrary cocycles in `EichlerCocycle k`. The
    `EichlerRealizationPair` hypothesis is the formal boundary-realization
    and Hecke-equivariance interface replacing the earlier weak placeholder.
    The remaining gap is upgrading that interface to the analytic statement
    `Ψ_f = periodOf f ∧ Ψ_Tpf = periodOf (T_p f)` once the concrete Eichler
    integral is available. Without such a link, the equality is false for the
    same reason `heckeOp_slash_commute` was false without modularity. -/
theorem heckeOp_period_polynomial
    (p : ℕ) (hp : 0 < p) (_hp_prime : p.Prime) (k : ℤ) (_f : ℍ → ℂ)
    (Ψ_f Ψ_Tpf : EichlerCocycle k)
    -- Boundary-realization predicate for source and Hecke-transformed cocycles.
    (hΨ_pair : EichlerRealizationPair p hp k _f Ψ_f Ψ_Tpf) :
    ∀ γ : SL(2, ℤ),
      Ψ_Tpf.c γ = fun τ =>
        ((p : ℂ) ^ (k - 1) * Ψ_f.c γ (posReal p hp • τ))
          + (1 / (p : ℂ)) * ∑ a ∈ Finset.range p,
              Ψ_f.c γ (heckePoint p hp a τ) := by
  exact hΨ_pair.hecke_cocycle

/-! ## Connection to L-functions (sketch)

If `f` is a weight-`k` Hecke eigenform with `T_p f = a_p · f` for all
primes `p`, then on the Eichler-cohomology side the cocycle of `f`
is an eigenvector for the Hecke action with the same eigenvalues `a_p`.
The Mellin transform of `f` then gives the Dirichlet L-series

      L(f, s) = ∑_{n ≥ 1} a_n n^{-s}     ( = ∏_p (1 - a_p p^{-s} + p^{k-1-2s})^{-1} )

whose analytic continuation and functional equation `s ↔ k − s` come
from the modular-invariance of `f`. This connects:

  • the Hecke eigenvalue `a_p`           (this file, via explicit interfaces)
  • the period polynomial cocycle `Ψ_f`   (EML.EichlerIntegral, in parallel)
  • the L-function `L(f, s)`              (future formalization).

The bridge from `Ψ_f` to `L(f, s)` is the Eichler-Shimura isomorphism,
and from `L(f, s)` to its Euler product is precisely the Hecke
eigenform hypothesis. Each step is a separate multi-month formalization
project in its own right. -/

/-! ## Remaining external interface hypothesis

This file has no proof placeholders. The genuine mathematical content that is
not derived from first principles here is now the analytic Manin/Eichler
input:

  * `EichlerRealizationPair.hecke_cocycle`. This packages the analytic
    Eichler-integral/Manin equivariance statement relating the period cocycle
    of `f` to the period cocycle of `T_p f`. A future proof should define the
    concrete Eichler integral and discharge the differentiation/integration
    bookkeeping.

The prime Diamond-Shurman coset decomposition, the `GL₂(ℝ)⁺` lift, the
slash-sum formula, and the coefficient-form Hecke slash theorem are formalized
above. `HeckeSlashCompatibility` remains only as a backwards-compatible
interface predicate with `heckeSlashCompatibility_all` providing it for prime
`p`. -/

end EML.Identities.HeckeAction
