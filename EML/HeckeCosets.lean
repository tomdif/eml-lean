/-
  # Arithmetic skeleton for the prime Hecke coset representatives

  This file proves the concrete matrix arithmetic behind the usual
  representatives for `Γ \ M_p`:

      A_a = [[1, a], [0, p]],  a mod p
      A_∞ = [[p, 0], [0, 1]].

  The file proves the first-principles arithmetic core of the prime
  Diamond-Shurman coset calculation:

  * determinant membership of the standard representatives;
  * normalization by powers of the translation matrix `T`;
  * uniqueness/disjointness of the finite and infinite branches;
  * a Bézout/Hermite first-column reduction;
  * existence of a standard representative for every determinant-`p` matrix.
  * the direct indexed `∃!` theorem for the `p + 1` representatives;
  * the finite right-action permutation induced by multiplying by
    `SL(2,ℤ)` on the right.

  `EML.HeckeAction` lifts this arithmetic result to `GL₂(ℝ)⁺` and proves the
  prime Hecke slash-compatibility theorem for the analytic Hecke sum.
-/
import Mathlib.NumberTheory.Modular
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic

open Matrix
open scoped MatrixGroups BigOperators

namespace EML.Identities.HeckeCosets

abbrev Mat2 := Matrix (Fin 2) (Fin 2) ℤ

/-- Left equivalence of integer `2 × 2` matrices under multiplication by `SL(2,ℤ)`. -/
def LeftEquivalent (A B : Mat2) : Prop :=
  ∃ γ : SL(2, ℤ), (γ : Mat2) * A = B

theorem leftEquivalent_refl (A : Mat2) : LeftEquivalent A A := by
  refine ⟨1, ?_⟩
  simp

theorem leftEquivalent_trans {A B C : Mat2}
    (hAB : LeftEquivalent A B) (hBC : LeftEquivalent B C) :
    LeftEquivalent A C := by
  rcases hAB with ⟨γ, hγ⟩
  rcases hBC with ⟨δ, hδ⟩
  refine ⟨δ * γ, ?_⟩
  calc
    ((δ * γ : SL(2, ℤ)) : Mat2) * A = (δ : Mat2) * ((γ : Mat2) * A) := by
      simp [Matrix.mul_assoc]
    _ = (δ : Mat2) * B := by rw [hγ]
    _ = C := hδ

theorem leftEquivalent_symm {A B : Mat2} (hAB : LeftEquivalent A B) :
    LeftEquivalent B A := by
  rcases hAB with ⟨γ, hγ⟩
  refine ⟨γ⁻¹, ?_⟩
  rw [← hγ]
  calc
    ((γ⁻¹ : SL(2, ℤ)) : Mat2) * ((γ : Mat2) * A)
        = (((γ⁻¹ * γ : SL(2, ℤ)) : Mat2) * A) := by
          rw [Matrix.SpecialLinearGroup.coe_mul]
          rw [Matrix.mul_assoc]
    _ = A := by simp

theorem leftEquivalent_of_common_left_mul {A B M : Mat2} {γA γB : SL(2, ℤ)}
    (hA : (γA : Mat2) * M = A) (hB : (γB : Mat2) * M = B) :
    LeftEquivalent A B := by
  refine ⟨γB * γA⁻¹, ?_⟩
  rw [← hA]
  calc
    ((γB * γA⁻¹ : SL(2, ℤ)) : Mat2) * ((γA : Mat2) * M)
        = (γB : Mat2) * ((((γA⁻¹ * γA : SL(2, ℤ)) : Mat2) * M)) := by
          rw [Matrix.SpecialLinearGroup.coe_mul]
          rw [Matrix.SpecialLinearGroup.coe_mul]
          rw [Matrix.mul_assoc]
          rw [Matrix.mul_assoc]
    _ = (γB : Mat2) * M := by simp
    _ = B := hB

theorem right_mul_sl_inv_cancel (M : Mat2) (γ : SL(2, ℤ)) :
    (M * (γ : Mat2)) * ((γ⁻¹ : SL(2, ℤ)) : Mat2) = M := by
  calc
    (M * (γ : Mat2)) * ((γ⁻¹ : SL(2, ℤ)) : Mat2)
        = M * (((γ * γ⁻¹ : SL(2, ℤ)) : Mat2)) := by
          rw [Matrix.SpecialLinearGroup.coe_mul]
          rw [Matrix.mul_assoc]
    _ = M := by simp

theorem leftEquivalent_right_mul_inv {M N : Mat2} {γ : SL(2, ℤ)}
    (h : LeftEquivalent (M * (γ : Mat2)) N) :
    LeftEquivalent (N * ((γ⁻¹ : SL(2, ℤ)) : Mat2)) M := by
  rcases h with ⟨δ, hδ⟩
  refine ⟨δ⁻¹, ?_⟩
  rw [← hδ]
  calc
    ((δ⁻¹ : SL(2, ℤ)) : Mat2) *
          (((δ : Mat2) * (M * (γ : Mat2))) * ((γ⁻¹ : SL(2, ℤ)) : Mat2))
        = (((δ⁻¹ * δ : SL(2, ℤ)) : Mat2) *
            ((M * (γ : Mat2)) * ((γ⁻¹ : SL(2, ℤ)) : Mat2))) := by
          rw [Matrix.SpecialLinearGroup.coe_mul]
          rw [Matrix.mul_assoc]
          rw [Matrix.mul_assoc]
          rw [Matrix.mul_assoc]
    _ = (M * (γ : Mat2)) * ((γ⁻¹ : SL(2, ℤ)) : Mat2) := by simp
    _ = M := right_mul_sl_inv_cancel M γ

theorem leftEquivalent_right_mul {M N : Mat2} (h : LeftEquivalent M N)
    (γ : SL(2, ℤ)) :
    LeftEquivalent (M * (γ : Mat2)) (N * (γ : Mat2)) := by
  rcases h with ⟨δ, hδ⟩
  refine ⟨δ, ?_⟩
  rw [← hδ]
  rw [Matrix.mul_assoc]

/-- The finite Hecke representative `[[1, a], [0, p]]`. -/
def finiteRep (p a : ℤ) : Mat2 :=
  !![1, a; 0, p]

/-- The infinite Hecke representative `[[p, 0], [0, 1]]`. -/
def infinityRep (p : ℤ) : Mat2 :=
  !![p, 0; 0, 1]

/-- A non-normalized infinite-branch representative `[[p, b], [0, 1]]`. -/
def infinityRepWith (p b : ℤ) : Mat2 :=
  !![p, b; 0, 1]

@[simp]
theorem finiteRep_det (p a : ℤ) : (finiteRep p a).det = p := by
  simp [finiteRep, Matrix.det_fin_two_of]

@[simp]
theorem infinityRep_det (p : ℤ) : (infinityRep p).det = p := by
  simp [infinityRep, Matrix.det_fin_two_of]

@[simp]
theorem infinityRepWith_det (p b : ℤ) : (infinityRepWith p b).det = p := by
  simp [infinityRepWith, Matrix.det_fin_two_of]

@[simp]
theorem finiteRep_inj {p a b : ℤ} :
    finiteRep p a = finiteRep p b ↔ a = b := by
  constructor
  · intro h
    exact congr_fun (congr_fun h 0) 1
  · intro h
    simp [finiteRep, h]

@[simp]
theorem infinityRepWith_eq_infinityRep {p b : ℤ} :
    infinityRepWith p b = infinityRep p ↔ b = 0 := by
  constructor
  · intro h
    exact congr_fun (congr_fun h 0) 1
  · intro h
    simp [infinityRepWith, infinityRep, h]

/-- The underlying matrix of the integral translation `T^n`. -/
theorem coe_T_zpow (n : ℤ) :
    ((ModularGroup.T ^ n : SL(2, ℤ)) : Mat2) = !![1, n; 0, 1] := by
  exact ModularGroup.coe_T_zpow n

/-- Left multiplication by `T^n` shifts the finite representative parameter by `n * p`. -/
theorem T_zpow_mul_finiteRep (p a n : ℤ) :
    ((ModularGroup.T ^ n : SL(2, ℤ)) : Mat2) * finiteRep p a =
      finiteRep p (a + n * p) := by
  rw [coe_T_zpow]
  simp [finiteRep]

/-- Left multiplication by `T^n` shifts the infinite-branch top-right entry by `n`. -/
theorem T_zpow_mul_infinityRepWith (p b n : ℤ) :
    ((ModularGroup.T ^ n : SL(2, ℤ)) : Mat2) * infinityRepWith p b =
      infinityRepWith p (b + n) := by
  rw [coe_T_zpow]
  simp [infinityRepWith]

/-- If `β = a + p*t`, then a translation sends `A_β` to `A_a`. -/
theorem finiteRep_normalize_of_eq (p a β t : ℤ)
    (hβ : β = a + p * t) :
    ((ModularGroup.T ^ (-t) : SL(2, ℤ)) : Mat2) * finiteRep p β =
      finiteRep p a := by
  rw [T_zpow_mul_finiteRep, hβ]
  ring_nf

/-- Congruent finite-branch parameters determine the same left `SL(2,ℤ)` coset. -/
theorem finiteRep_normalize_of_modEq (p a β : ℤ)
    (hβ : a ≡ β [ZMOD p]) :
    ∃ γ : SL(2, ℤ), (γ : Mat2) * finiteRep p β = finiteRep p a := by
  rcases Int.modEq_iff_add_fac.mp hβ with ⟨t, ht⟩
  refine ⟨ModularGroup.T ^ (-t), ?_⟩
  exact finiteRep_normalize_of_eq p a β t ht

/-- Every finite-branch parameter has a canonical representative `0 ≤ a < p`. -/
theorem finiteRep_normalize (p β : ℤ) (hp : 0 < p) :
    ∃ a : ℤ, 0 ≤ a ∧ a < p ∧
      ∃ γ : SL(2, ℤ), (γ : Mat2) * finiteRep p β = finiteRep p a := by
  rcases Int.existsUnique_equiv β hp with ⟨a, ha0, hap, hmod⟩
  exact ⟨a, ha0, hap, finiteRep_normalize_of_modEq p a β hmod⟩

/-- A translation sends every non-normalized infinite-branch representative to `A_∞`. -/
theorem infinityRepWith_normalize (p b : ℤ) :
    ∃ γ : SL(2, ℤ), (γ : Mat2) * infinityRepWith p b = infinityRep p := by
  refine ⟨ModularGroup.T ^ (-b), ?_⟩
  rw [T_zpow_mul_infinityRepWith]
  simp [infinityRepWith, infinityRep]

/-! ## Uniqueness and disjointness of the representative branches -/

/--
Finite representatives are in the same left `SL(2,ℤ)` coset exactly when
their parameters are congruent modulo `p`.
-/
theorem finiteRep_leftEquivalent_iff_modEq {p a b : ℤ} :
    LeftEquivalent (finiteRep p a) (finiteRep p b) ↔ a ≡ b [ZMOD p] := by
  constructor
  · rintro ⟨γ, hγ⟩
    have h00 : (γ : Mat2) 0 0 = 1 := by
      have hentry := congr_fun (congr_fun hγ 0) 0
      simpa [Matrix.mul_apply, Fin.sum_univ_two, finiteRep] using hentry
    have h01 : (γ : Mat2) 0 0 * a + (γ : Mat2) 0 1 * p = b := by
      have hentry := congr_fun (congr_fun hγ 0) 1
      simpa [Matrix.mul_apply, Fin.sum_univ_two, finiteRep] using hentry
    have hb : b = a + p * ((γ : Mat2) 0 1) := by
      rw [h00] at h01
      linarith
    exact Int.modEq_iff_add_fac.mpr ⟨(γ : Mat2) 0 1, hb⟩
  · intro hmod
    exact finiteRep_normalize_of_modEq p b a hmod.symm

/--
Canonical finite representatives `0 ≤ a,b < p` are unique in their left coset.
-/
theorem finiteRep_leftEquivalent_eq_of_bounds {p a b : ℤ}
    (ha0 : 0 ≤ a) (hap : a < p) (hb0 : 0 ≤ b) (hbp : b < p)
    (h : LeftEquivalent (finiteRep p a) (finiteRep p b)) :
    a = b := by
  have hmod := finiteRep_leftEquivalent_iff_modEq.mp h
  change a % p = b % p at hmod
  rw [Int.emod_eq_of_lt ha0 hap, Int.emod_eq_of_lt hb0 hbp] at hmod
  exact hmod

/-- No finite representative is left-equivalent to the infinite representative when `p > 1`. -/
theorem finiteRep_not_leftEquivalent_infinityRep {p a : ℤ} (hp : 1 < p) :
    ¬ LeftEquivalent (finiteRep p a) (infinityRep p) := by
  rintro ⟨γ, hγ⟩
  have h10 : (γ : Mat2) 1 0 = 0 := by
    have hentry := congr_fun (congr_fun hγ 1) 0
    simpa [Matrix.mul_apply, Fin.sum_univ_two, finiteRep, infinityRep] using hentry
  have h00 : (γ : Mat2) 0 0 = p := by
    have hentry := congr_fun (congr_fun hγ 0) 0
    simpa [Matrix.mul_apply, Fin.sum_univ_two, finiteRep, infinityRep] using hentry
  have hdet : ((γ : Mat2).det) = 1 := by
    simp [γ.2]
  have hdet_expand :
      (γ : Mat2) 0 0 * (γ : Mat2) 1 1 - (γ : Mat2) 0 1 * (γ : Mat2) 1 0 = 1 := by
    rw [← Matrix.det_fin_two (γ : Mat2)]
    exact hdet
  rw [h00, h10] at hdet_expand
  have hunit : p * ((γ : Mat2) 1 1) = 1 := by
    linarith
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hunit with hp1 | hpn1
  · linarith
  · linarith

/-- The infinite representative is not left-equivalent to any finite representative when `p > 1`. -/
theorem infinityRep_not_leftEquivalent_finiteRep {p a : ℤ} (hp : 1 < p) :
    ¬ LeftEquivalent (infinityRep p) (finiteRep p a) := by
  rintro ⟨γ, hγ⟩
  have h00 : (γ : Mat2) 0 0 * p = 1 := by
    have hentry := congr_fun (congr_fun hγ 0) 0
    simpa [Matrix.mul_apply, Fin.sum_univ_two, finiteRep, infinityRep] using hentry
  have hunit : p * ((γ : Mat2) 0 0) = 1 := by
    rw [mul_comm]
    exact h00
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hunit with hp1 | hpn1
  · linarith
  · linarith

/-- The canonical representatives in the prime-determinant left-coset decomposition. -/
def IsCanonicalPrimeRep (p : ℤ) (A : Mat2) : Prop :=
  (∃ a : ℤ, 0 ≤ a ∧ a < p ∧ A = finiteRep p a) ∨ A = infinityRep p

/--
The standard `p + 1` indexed representative family.

`some a` is the finite representative `[[1,a],[0,p]]`, while `none` is the
infinite representative `[[p,0],[0,1]]`.
-/
def indexedPrimeRep (p : ℕ) : Option (Fin p) → Mat2
  | some a => finiteRep (p : ℤ) ((a : ℕ) : ℤ)
  | none => infinityRep (p : ℤ)

theorem indexedPrimeRep_isCanonical (p : ℕ) (i : Option (Fin p)) :
    IsCanonicalPrimeRep (p : ℤ) (indexedPrimeRep p i) := by
  cases i with
  | none =>
      exact Or.inr rfl
  | some a =>
      refine Or.inl ⟨((a : ℕ) : ℤ), ?_, ?_, rfl⟩
      · exact_mod_cast Nat.zero_le (a : ℕ)
      · exact_mod_cast a.isLt

@[simp]
theorem indexedPrimeRep_det (p : ℕ) (i : Option (Fin p)) :
    (indexedPrimeRep p i).det = (p : ℤ) := by
  cases i with
  | none =>
      simp [indexedPrimeRep]
  | some a =>
      simp [indexedPrimeRep]

/-- Canonical prime representatives are unique up to left equivalence. -/
theorem canonicalPrimeRep_leftEquivalent_eq {p : ℤ} (hp : 1 < p) {A B : Mat2}
    (hA : IsCanonicalPrimeRep p A) (hB : IsCanonicalPrimeRep p B)
    (hAB : LeftEquivalent A B) :
    A = B := by
  rcases hA with ⟨a, ha0, hap, rfl⟩ | rfl
  · rcases hB with ⟨b, hb0, hbp, rfl⟩ | rfl
    · exact congr_arg (finiteRep p) (finiteRep_leftEquivalent_eq_of_bounds ha0 hap hb0 hbp hAB)
    · exact False.elim (finiteRep_not_leftEquivalent_infinityRep hp hAB)
  · rcases hB with ⟨b, _hb0, _hbp, rfl⟩ | rfl
    · exact False.elim (infinityRep_not_leftEquivalent_finiteRep hp hAB)
    · rfl

theorem indexedPrimeRep_injective (p : ℕ) (hp : p.Prime) :
    Function.Injective (indexedPrimeRep p) := by
  intro i j hij
  have hpZ : (1 : ℤ) < (p : ℤ) := by exact_mod_cast hp.one_lt
  cases i with
  | none =>
      cases j with
      | none => rfl
      | some b =>
          exfalso
          have hLE' : LeftEquivalent (indexedPrimeRep p none) (indexedPrimeRep p (some b)) := by
            rw [← hij]
            exact leftEquivalent_refl _
          have hLE : LeftEquivalent (infinityRep (p : ℤ))
              (finiteRep (p : ℤ) ((b : ℕ) : ℤ)) := by
            simpa [indexedPrimeRep] using hLE'
          exact infinityRep_not_leftEquivalent_finiteRep hpZ hLE
  | some a =>
      cases j with
      | none =>
          exfalso
          have hLE' : LeftEquivalent (indexedPrimeRep p (some a)) (indexedPrimeRep p none) := by
            rw [hij]
            exact leftEquivalent_refl _
          have hLE : LeftEquivalent (finiteRep (p : ℤ) ((a : ℕ) : ℤ))
              (infinityRep (p : ℤ)) := by
            simpa [indexedPrimeRep] using hLE'
          exact finiteRep_not_leftEquivalent_infinityRep hpZ hLE
      | some b =>
          apply congrArg some
          have hInt : ((a : ℕ) : ℤ) = ((b : ℕ) : ℤ) := by
            exact finiteRep_inj.mp hij
          have hNat : (a : ℕ) = (b : ℕ) := by exact_mod_cast hInt
          exact Fin.ext hNat

/--
The indexed prime representatives are pairwise disjoint modulo left
`SL(2,ℤ)` equivalence.
-/
theorem indexedPrimeRep_leftEquivalent_iff_eq
    (p : ℕ) (hp : p.Prime) (i j : Option (Fin p)) :
    LeftEquivalent (indexedPrimeRep p i) (indexedPrimeRep p j) ↔ i = j := by
  constructor
  · intro h
    apply indexedPrimeRep_injective p hp
    have hpZ : (1 : ℤ) < (p : ℤ) := by exact_mod_cast hp.one_lt
    exact canonicalPrimeRep_leftEquivalent_eq hpZ
      (indexedPrimeRep_isCanonical p i) (indexedPrimeRep_isCanonical p j) h
  · intro h
    rw [h]
    exact leftEquivalent_refl _

theorem canonicalPrimeRep_eq_indexed (p : ℕ) (hp : p.Prime) {A : Mat2}
    (hA : IsCanonicalPrimeRep (p : ℤ) A) :
    ∃ i : Option (Fin p), indexedPrimeRep p i = A := by
  rcases hA with ⟨a, ha0, hap, rfl⟩ | rfl
  · let i : Fin p := ⟨a.toNat, by
      rw [Int.toNat_lt_of_ne_zero hp.ne_zero]
      exact hap⟩
    refine ⟨some i, ?_⟩
    simp [indexedPrimeRep, i, Int.toNat_of_nonneg ha0]
  · exact ⟨none, rfl⟩

/-! ## First-column reduction: the Hermite-normal-form entry point -/

/-- The gcd of the first column divides the determinant. -/
theorem firstColumn_gcd_dvd_det (M : Mat2) :
    (Int.gcd (M 0 0) (M 1 0) : ℤ) ∣ M.det := by
  rw [Matrix.det_fin_two]
  exact dvd_sub
    (dvd_mul_of_dvd_left (Int.gcd_dvd_left (M 0 0) (M 1 0)) _)
    (dvd_mul_of_dvd_right (Int.gcd_dvd_right (M 0 0) (M 1 0)) _)

/-- If the determinant is nonzero, then the first column is nonzero. -/
theorem firstColumn_nonzero_of_det_ne_zero {M : Mat2} (hdet : M.det ≠ 0) :
    M 0 0 ≠ 0 ∨ M 1 0 ≠ 0 := by
  by_contra h
  push Not at h
  exact hdet (by simp [Matrix.det_fin_two, h.1, h.2])

/--
First-column Hermite step.

For any integer `2 × 2` matrix whose first column is nonzero, an explicit
Bézout matrix in `SL(2,ℤ)` sends that column to `(g, 0)`, where
`g = gcd(M₀₀, M₁₀)`.
-/
theorem exists_left_mul_firstColumn_gcd (M : Mat2)
    (hcol : M 0 0 ≠ 0 ∨ M 1 0 ≠ 0) :
    ∃ γ : SL(2, ℤ),
      (((γ : Mat2) * M) 0 0 = (Int.gcd (M 0 0) (M 1 0) : ℤ)) ∧
      (((γ : Mat2) * M) 1 0 = 0) := by
  let a := M 0 0
  let c := M 1 0
  let G : ℤ := (Int.gcd a c : ℤ)
  have hgpos : 0 < Int.gcd a c := by
    rcases hcol with ha | hc
    · exact Int.gcd_pos_of_ne_zero_left c (by simpa [a] using ha)
    · exact Int.gcd_pos_of_ne_zero_right a (by simpa [c] using hc)
  rcases Int.exists_gcd_one (m := a) (n := c) hgpos with
    ⟨m, n, hmn_gcd, ha, hc⟩
  have haG : a = m * G := by
    simpa [G] using ha
  have hcG : c = n * G := by
    simpa [G] using hc
  let u := m.gcdA n
  let v := m.gcdB n
  have hbez : m * u + n * v = (1 : ℤ) := by
    have h := Int.gcd_eq_gcd_ab m n
    rw [hmn_gcd] at h
    norm_num at h
    exact h.symm
  let γ : SL(2, ℤ) :=
    ⟨!![u, v; -n, m], by
      rw [Matrix.det_fin_two_of]
      rw [← hbez]
      ring⟩
  refine ⟨γ, ?_, ?_⟩
  · rw [show (((γ : Mat2) * M) 0 0) = u * a + v * c by
      change (((!![u, v; -n, m] : Mat2) * M) 0 0) = u * a + v * c
      simp [Matrix.mul_apply, Fin.sum_univ_two, a, c]]
    change u * a + v * c = G
    rw [haG, hcG]
    calc
      u * (m * G) + v * (n * G) = (m * u + n * v) * G := by ring
      _ = G := by rw [hbez]; ring
  · rw [show (((γ : Mat2) * M) 1 0) = -n * a + m * c by
      change (((!![u, v; -n, m] : Mat2) * M) 1 0) = -n * a + m * c
      simp [Matrix.mul_apply, Fin.sum_univ_two, a, c]]
    rw [haG, hcG]
    ring_nf

/-- First-column reduction is available for every nonzero-determinant matrix. -/
theorem exists_left_mul_firstColumn_gcd_of_det_ne_zero (M : Mat2) (hdet : M.det ≠ 0) :
    ∃ γ : SL(2, ℤ),
      (((γ : Mat2) * M) 0 0 = (Int.gcd (M 0 0) (M 1 0) : ℤ)) ∧
      (((γ : Mat2) * M) 1 0 = 0) :=
  exists_left_mul_firstColumn_gcd M (firstColumn_nonzero_of_det_ne_zero hdet)

/--
After first-column reduction, the bottom-right entry carries the determinant:
`g * N₁₁ = det M`.
-/
theorem exists_left_mul_firstColumn_gcd_det_relation (M : Mat2) (hdet : M.det ≠ 0) :
    ∃ γ : SL(2, ℤ),
      let N : Mat2 := (γ : Mat2) * M
      N 0 0 = (Int.gcd (M 0 0) (M 1 0) : ℤ) ∧
      N 1 0 = 0 ∧
      N.det = M.det ∧
      (Int.gcd (M 0 0) (M 1 0) : ℤ) * N 1 1 = M.det := by
  rcases exists_left_mul_firstColumn_gcd_of_det_ne_zero M hdet with ⟨γ, h00, h10⟩
  refine ⟨γ, ?_⟩
  dsimp
  have hγdet : ((γ : Mat2).det) = 1 := by
    simp [γ.2]
  have hdetN : (((γ : Mat2) * M).det) = M.det := by
    rw [Matrix.det_mul, hγdet, one_mul]
  have hdet_expand :
      (((γ : Mat2) * M).det) =
        (Int.gcd (M 0 0) (M 1 0) : ℤ) * (((γ : Mat2) * M) 1 1) := by
    rw [Matrix.det_fin_two, h00, h10]
    ring
  exact ⟨h00, h10, hdetN, by rw [← hdetN, hdet_expand]⟩

/--
Existence half of the determinant-prime Hecke representative decomposition.

If an integer `2 × 2` matrix has determinant `p` with `p` prime, then it is
left-equivalent under `SL(2,ℤ)` either to one of the finite representatives
`[[1, a], [0, p]]` with `0 ≤ a < p`, or to the infinite representative
`[[p, 0], [0, 1]]`.

This is the main arithmetic content of the Diamond-Shurman coset calculation.
The later theorems below upgrade it to a unique canonical form and right-action
landing theorem for the indexed `p + 1` representatives.
-/
theorem exists_left_equiv_prime_det_rep (p : ℕ) (hp : p.Prime) (M : Mat2)
    (hdet : M.det = (p : ℤ)) :
    (∃ a : ℤ, 0 ≤ a ∧ a < (p : ℤ) ∧
      ∃ γ : SL(2, ℤ), (γ : Mat2) * M = finiteRep (p : ℤ) a) ∨
    (∃ γ : SL(2, ℤ), (γ : Mat2) * M = infinityRep (p : ℤ)) := by
  have hdet_ne : M.det ≠ 0 := by
    rw [hdet]
    exact_mod_cast hp.ne_zero
  rcases exists_left_mul_firstColumn_gcd_det_relation M hdet_ne with
    ⟨γ, h00, h10, _hdetN, hrel⟩
  let N : Mat2 := (γ : Mat2) * M
  have h00N : N 0 0 = (Int.gcd (M 0 0) (M 1 0) : ℤ) := by
    simpa [N] using h00
  have h10N : N 1 0 = 0 := by
    simpa [N] using h10
  have hrelp :
      (Int.gcd (M 0 0) (M 1 0) : ℤ) * N 1 1 = (p : ℤ) := by
    simpa [N, hdet] using hrel
  have hGdvdZ : (Int.gcd (M 0 0) (M 1 0) : ℤ) ∣ (p : ℤ) := by
    rw [← hdet]
    exact firstColumn_gcd_dvd_det M
  have hGdvd : Int.gcd (M 0 0) (M 1 0) ∣ p := by
    exact Int.natCast_dvd_natCast.mp hGdvdZ
  rcases hp.eq_one_or_self_of_dvd (Int.gcd (M 0 0) (M 1 0)) hGdvd with hG | hG
  · have hN11 : N 1 1 = (p : ℤ) := by
      rw [hG] at hrelp
      norm_num at hrelp
      exact hrelp
    have hN_eq : N = finiteRep (p : ℤ) (N 0 1) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [finiteRep, h00N, h10N, hN11, hG]
    have hpZ : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.pos
    rcases finiteRep_normalize (p : ℤ) (N 0 1) hpZ with
      ⟨a, ha0, hap, δ, hδ⟩
    refine Or.inl ⟨a, ha0, hap, δ * γ, ?_⟩
    calc
      ((δ * γ : SL(2, ℤ)) : Mat2) * M
          = (δ : Mat2) * ((γ : Mat2) * M) := by simp [Matrix.mul_assoc]
      _ = (δ : Mat2) * N := by rfl
      _ = (δ : Mat2) * finiteRep (p : ℤ) (N 0 1) :=
          congr_arg (fun X : Mat2 => (δ : Mat2) * X) hN_eq
      _ = finiteRep (p : ℤ) a := hδ
  · have hN11 : N 1 1 = 1 := by
      rw [hG] at hrelp
      have hpZ_ne : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
      have : (p : ℤ) * N 1 1 = (p : ℤ) * 1 := by simpa using hrelp
      exact mul_left_cancel₀ hpZ_ne this
    have hN_eq : N = infinityRepWith (p : ℤ) (N 0 1) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [infinityRepWith, h00N, h10N, hN11, hG]
    rcases infinityRepWith_normalize (p : ℤ) (N 0 1) with ⟨δ, hδ⟩
    refine Or.inr ⟨δ * γ, ?_⟩
    calc
      ((δ * γ : SL(2, ℤ)) : Mat2) * M
          = (δ : Mat2) * ((γ : Mat2) * M) := by simp [Matrix.mul_assoc]
      _ = (δ : Mat2) * N := by rfl
      _ = (δ : Mat2) * infinityRepWith (p : ℤ) (N 0 1) :=
          congr_arg (fun X : Mat2 => (δ : Mat2) * X) hN_eq
      _ = infinityRep (p : ℤ) := hδ

/--
Every determinant-`p` matrix has a canonical representative in its left
`SL(2,ℤ)` coset.
-/
theorem exists_canonicalPrimeRep_leftEquivalent_of_prime_det
    (p : ℕ) (hp : p.Prime) (M : Mat2) (hdet : M.det = (p : ℤ)) :
    ∃ A : Mat2, IsCanonicalPrimeRep (p : ℤ) A ∧ LeftEquivalent M A := by
  rcases exists_left_equiv_prime_det_rep p hp M hdet with hfin | hinf
  · rcases hfin with ⟨a, ha0, hap, γ, hγ⟩
    exact ⟨finiteRep (p : ℤ) a, Or.inl ⟨a, ha0, hap, rfl⟩, ⟨γ, hγ⟩⟩
  · rcases hinf with ⟨γ, hγ⟩
    exact ⟨infinityRep (p : ℤ), Or.inr rfl, ⟨γ, hγ⟩⟩

/--
Full canonical form for the prime determinant left-coset decomposition:
the canonical representative exists and is unique.
-/
theorem existsUnique_canonicalPrimeRep_leftEquivalent_of_prime_det
    (p : ℕ) (hp : p.Prime) (M : Mat2) (hdet : M.det = (p : ℤ)) :
    ∃ A : Mat2,
      IsCanonicalPrimeRep (p : ℤ) A ∧ LeftEquivalent M A ∧
      ∀ B : Mat2, IsCanonicalPrimeRep (p : ℤ) B → LeftEquivalent M B → B = A := by
  rcases exists_canonicalPrimeRep_leftEquivalent_of_prime_det p hp M hdet with
    ⟨A, hA, hMA⟩
  refine ⟨A, hA, hMA, ?_⟩
  intro B hB hMB
  have hpZ : (1 : ℤ) < (p : ℤ) := by exact_mod_cast hp.one_lt
  have hAB : LeftEquivalent A B := leftEquivalent_trans (leftEquivalent_symm hMA) hMB
  exact (canonicalPrimeRep_leftEquivalent_eq hpZ hA hB hAB).symm

/--
Textbook indexed form of the prime Hecke coset decomposition:
every determinant-`p` integer matrix has a unique left `SL(2,ℤ)` coset
representative among the `p + 1` indexed matrices
`[[1,a],[0,p]]` and `[[p,0],[0,1]]`.
-/
theorem existsUnique_indexedPrimeRep_leftEquivalent_of_prime_det
    (p : ℕ) (hp : p.Prime) (M : Mat2) (hdet : M.det = (p : ℤ)) :
    ∃! i : Option (Fin p), LeftEquivalent M (indexedPrimeRep p i) := by
  rcases existsUnique_canonicalPrimeRep_leftEquivalent_of_prime_det p hp M hdet with
    ⟨A, hA, hMA, huniq⟩
  rcases canonicalPrimeRep_eq_indexed p hp hA with ⟨j, hj⟩
  refine ⟨j, ?_, ?_⟩
  · change LeftEquivalent M (indexedPrimeRep p j)
    rw [hj]
    exact hMA
  · intro k hk
    apply indexedPrimeRep_injective p hp
    have hkA : indexedPrimeRep p k = A :=
      huniq (indexedPrimeRep p k) (indexedPrimeRep_isCanonical p k) hk
    rw [hkA, hj]

theorem finiteRep_mul_sl_det (p : ℕ) (a : ℤ) (γ : SL(2, ℤ)) :
    (finiteRep (p : ℤ) a * (γ : Mat2)).det = (p : ℤ) := by
  rw [Matrix.det_mul, finiteRep_det]
  have hγdet : ((γ : Mat2).det) = 1 := by
    simp [γ.2]
  rw [hγdet, mul_one]

theorem infinityRep_mul_sl_det (p : ℕ) (γ : SL(2, ℤ)) :
    (infinityRep (p : ℤ) * (γ : Mat2)).det = (p : ℤ) := by
  rw [Matrix.det_mul, infinityRep_det]
  have hγdet : ((γ : Mat2).det) = 1 := by
    simp [γ.2]
  rw [hγdet, mul_one]

/--
Right multiplication of a finite Hecke representative by `SL(2,ℤ)` lands in a
unique canonical left coset. This is the formal reindexing existence/uniqueness
needed before proving the Hecke slash-action sum compatibility.
-/
theorem finiteRep_right_mul_existsUnique_canonicalPrimeRep
    (p : ℕ) (hp : p.Prime) (a : ℤ) (γ : SL(2, ℤ)) :
    ∃ A : Mat2,
      IsCanonicalPrimeRep (p : ℤ) A ∧
      LeftEquivalent (finiteRep (p : ℤ) a * (γ : Mat2)) A ∧
      ∀ B : Mat2, IsCanonicalPrimeRep (p : ℤ) B →
        LeftEquivalent (finiteRep (p : ℤ) a * (γ : Mat2)) B → B = A :=
  existsUnique_canonicalPrimeRep_leftEquivalent_of_prime_det p hp
    (finiteRep (p : ℤ) a * (γ : Mat2))
    (finiteRep_mul_sl_det p a γ)

/--
Right multiplication of the infinite Hecke representative by `SL(2,ℤ)` lands
in a unique canonical left coset.
-/
theorem infinityRep_right_mul_existsUnique_canonicalPrimeRep
    (p : ℕ) (hp : p.Prime) (γ : SL(2, ℤ)) :
    ∃ A : Mat2,
      IsCanonicalPrimeRep (p : ℤ) A ∧
      LeftEquivalent (infinityRep (p : ℤ) * (γ : Mat2)) A ∧
      ∀ B : Mat2, IsCanonicalPrimeRep (p : ℤ) B →
        LeftEquivalent (infinityRep (p : ℤ) * (γ : Mat2)) B → B = A :=
  existsUnique_canonicalPrimeRep_leftEquivalent_of_prime_det p hp
    (infinityRep (p : ℤ) * (γ : Mat2))
    (infinityRep_mul_sl_det p γ)

/--
Right multiplication of any indexed Hecke representative by `SL(2,ℤ)` lands
in a unique canonical left coset.
-/
theorem indexedPrimeRep_right_mul_existsUnique_canonicalPrimeRep
    (p : ℕ) (hp : p.Prime) (i : Option (Fin p)) (γ : SL(2, ℤ)) :
    ∃ A : Mat2,
      IsCanonicalPrimeRep (p : ℤ) A ∧
      LeftEquivalent (indexedPrimeRep p i * (γ : Mat2)) A ∧
      ∀ B : Mat2, IsCanonicalPrimeRep (p : ℤ) B →
        LeftEquivalent (indexedPrimeRep p i * (γ : Mat2)) B → B = A := by
  cases i with
  | none =>
      exact infinityRep_right_mul_existsUnique_canonicalPrimeRep p hp γ
  | some a =>
      exact finiteRep_right_mul_existsUnique_canonicalPrimeRep p hp ((a : ℕ) : ℤ) γ

/--
Finite-index right-action reindexing skeleton.

For every source index `i` and every `γ ∈ SL(2,ℤ)`, there is a unique target
index `j` such that `indexedPrimeRep p i * γ` is left-equivalent to
`indexedPrimeRep p j`.
-/
theorem indexedPrimeRep_right_mul_existsUnique_index
    (p : ℕ) (hp : p.Prime) (i : Option (Fin p)) (γ : SL(2, ℤ)) :
    ∃ j : Option (Fin p),
      LeftEquivalent (indexedPrimeRep p i * (γ : Mat2)) (indexedPrimeRep p j) ∧
      ∀ k : Option (Fin p),
        LeftEquivalent (indexedPrimeRep p i * (γ : Mat2)) (indexedPrimeRep p k) → k = j := by
  rcases indexedPrimeRep_right_mul_existsUnique_canonicalPrimeRep p hp i γ with
    ⟨A, hA, hLE, huniq⟩
  rcases canonicalPrimeRep_eq_indexed p hp hA with ⟨j, hj⟩
  refine ⟨j, ?_, ?_⟩
  · rw [hj]
    exact hLE
  · intro k hk
    apply indexedPrimeRep_injective p hp
    have hkA : indexedPrimeRep p k = A :=
      huniq (indexedPrimeRep p k) (indexedPrimeRep_isCanonical p k) hk
    rw [hkA, hj]

/-- The noncomputable target index induced by right multiplication. -/
noncomputable def indexedPrimeRepRightTargetIndex
    (p : ℕ) (hp : p.Prime) (i : Option (Fin p)) (γ : SL(2, ℤ)) :
    Option (Fin p) :=
  Classical.choose (indexedPrimeRep_right_mul_existsUnique_index p hp i γ)

theorem indexedPrimeRepRightTargetIndex_spec
    (p : ℕ) (hp : p.Prime) (i : Option (Fin p)) (γ : SL(2, ℤ)) :
    LeftEquivalent (indexedPrimeRep p i * (γ : Mat2))
      (indexedPrimeRep p (indexedPrimeRepRightTargetIndex p hp i γ)) :=
  (Classical.choose_spec (indexedPrimeRep_right_mul_existsUnique_index p hp i γ)).1

theorem indexedPrimeRepRightTargetIndex_unique
    (p : ℕ) (hp : p.Prime) (i k : Option (Fin p)) (γ : SL(2, ℤ))
    (hk : LeftEquivalent (indexedPrimeRep p i * (γ : Mat2)) (indexedPrimeRep p k)) :
    k = indexedPrimeRepRightTargetIndex p hp i γ :=
  (Classical.choose_spec (indexedPrimeRep_right_mul_existsUnique_index p hp i γ)).2 k hk

@[simp]
theorem indexedPrimeRepRightTargetIndex_one
    (p : ℕ) (hp : p.Prime) (i : Option (Fin p)) :
    indexedPrimeRepRightTargetIndex p hp i (1 : SL(2, ℤ)) = i := by
  symm
  apply indexedPrimeRepRightTargetIndex_unique
  simpa using leftEquivalent_refl (indexedPrimeRep p i)

theorem indexedPrimeRepRightTargetIndex_inv_apply
    (p : ℕ) (hp : p.Prime) (i : Option (Fin p)) (γ : SL(2, ℤ)) :
    indexedPrimeRepRightTargetIndex p hp
        (indexedPrimeRepRightTargetIndex p hp i γ) (γ⁻¹) = i := by
  symm
  apply indexedPrimeRepRightTargetIndex_unique
  exact leftEquivalent_right_mul_inv (indexedPrimeRepRightTargetIndex_spec p hp i γ)

theorem indexedPrimeRepRightTargetIndex_apply_inv
    (p : ℕ) (hp : p.Prime) (i : Option (Fin p)) (γ : SL(2, ℤ)) :
    indexedPrimeRepRightTargetIndex p hp
        (indexedPrimeRepRightTargetIndex p hp i (γ⁻¹)) γ = i := by
  simpa using
    (indexedPrimeRepRightTargetIndex_inv_apply p hp i (γ⁻¹))

theorem indexedPrimeRepRightTargetIndex_mul
    (p : ℕ) (hp : p.Prime) (i : Option (Fin p)) (γ₁ γ₂ : SL(2, ℤ)) :
    indexedPrimeRepRightTargetIndex p hp
        (indexedPrimeRepRightTargetIndex p hp i γ₁) γ₂ =
      indexedPrimeRepRightTargetIndex p hp i (γ₁ * γ₂) := by
  apply indexedPrimeRepRightTargetIndex_unique
  have h1 := indexedPrimeRepRightTargetIndex_spec p hp i γ₁
  have h2 := indexedPrimeRepRightTargetIndex_spec p hp
    (indexedPrimeRepRightTargetIndex p hp i γ₁) γ₂
  have h1γ₂ := leftEquivalent_right_mul h1 γ₂
  refine leftEquivalent_trans ?_ h2
  convert h1γ₂ using 1
  rw [Matrix.SpecialLinearGroup.coe_mul]
  rw [Matrix.mul_assoc]

/--
The permutation of the `p + 1` Hecke coset representatives induced by right
multiplication by `γ ∈ SL(2,ℤ)`.
-/
noncomputable def indexedPrimeRepRightEquiv
    (p : ℕ) (hp : p.Prime) (γ : SL(2, ℤ)) :
    Option (Fin p) ≃ Option (Fin p) where
  toFun := fun i => indexedPrimeRepRightTargetIndex p hp i γ
  invFun := fun i => indexedPrimeRepRightTargetIndex p hp i (γ⁻¹)
  left_inv := fun i => indexedPrimeRepRightTargetIndex_inv_apply p hp i γ
  right_inv := fun i => indexedPrimeRepRightTargetIndex_apply_inv p hp i γ

@[simp]
theorem indexedPrimeRepRightEquiv_apply
    (p : ℕ) (hp : p.Prime) (γ : SL(2, ℤ)) (i : Option (Fin p)) :
    indexedPrimeRepRightEquiv p hp γ i =
      indexedPrimeRepRightTargetIndex p hp i γ :=
  rfl

theorem indexedPrimeRepRightTargetIndex_bijective
    (p : ℕ) (hp : p.Prime) (γ : SL(2, ℤ)) :
    Function.Bijective (fun i : Option (Fin p) =>
      indexedPrimeRepRightTargetIndex p hp i γ) :=
  (indexedPrimeRepRightEquiv p hp γ).bijective

theorem indexedPrimeRepRightTargetIndex_sum_comp {β : Type*} [AddCommMonoid β]
    (p : ℕ) (hp : p.Prime) (γ : SL(2, ℤ)) (F : Option (Fin p) → β) :
    (∑ i : Option (Fin p), F (indexedPrimeRepRightTargetIndex p hp i γ)) =
      ∑ i : Option (Fin p), F i := by
  simpa [indexedPrimeRepRightEquiv] using
    (indexedPrimeRepRightEquiv p hp γ).sum_comp F

theorem indexedPrimeRepRightEquiv_sum_comp {β : Type*} [AddCommMonoid β]
    (p : ℕ) (hp : p.Prime) (γ : SL(2, ℤ)) (F : Option (Fin p) → β) :
    (∑ i : Option (Fin p), F (indexedPrimeRepRightEquiv p hp γ i)) =
      ∑ i : Option (Fin p), F i :=
  (indexedPrimeRepRightEquiv p hp γ).sum_comp F

@[simp]
theorem indexedPrimeRepRightEquiv_one (p : ℕ) (hp : p.Prime) :
    indexedPrimeRepRightEquiv p hp (1 : SL(2, ℤ)) = Equiv.refl (Option (Fin p)) := by
  ext i
  simp [indexedPrimeRepRightEquiv]

theorem indexedPrimeRepRightEquiv_trans
    (p : ℕ) (hp : p.Prime) (γ₁ γ₂ : SL(2, ℤ)) :
    (indexedPrimeRepRightEquiv p hp γ₁).trans (indexedPrimeRepRightEquiv p hp γ₂) =
      indexedPrimeRepRightEquiv p hp (γ₁ * γ₂) := by
  ext i
  simp [indexedPrimeRepRightEquiv, indexedPrimeRepRightTargetIndex_mul]

end EML.Identities.HeckeCosets
