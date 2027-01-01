/-
  # Finite-mode cocycle-corrected spectral extraction

  This file packages the general n-mode version behind `TwoModeExtraction` and
  `ThreeModeExtraction`.

  A carrier-corrected observation has the form

      D n = sum_i c_i * λ_i^n.

  Any finite shift filter whose spectral response is one on a selected
  eigenvalue and zero on the others extracts that selected mode.  The final
  lemmas record the usual Lagrange/Vandermonde response denominator for
  separated eigenvalues.

  The observation-level theorems at the end prove the carrier version directly:
  if `F n` is a finite spectral signal plus a carrier `c n`, then the corrected
  adjacent difference

      F(n+1) - F n - (c(n+1) - c n)

  is a finite spectral signal with coefficients multiplied by `λ_i - 1`, and
  the same finite shift projectors isolate each corrected mode.
-/

import Mathlib.Tactic

namespace EML.Identities

namespace NModeExtraction

variable {K : Type*} [Field K]

/-- A finite sum of spectral modes. -/
def finiteModeSignal {ι : Type*} (modes : Finset ι)
    (coeff eig : ι → K) (n : ℕ) : K :=
  ∑ i ∈ modes, coeff i * eig i ^ n

/-- A finite shift filter applied to a sequence. -/
def finiteShiftProject (support : Finset ℕ) (weight : ℕ → K)
    (D : ℕ → K) (n : ℕ) : K :=
  ∑ r ∈ support, weight r * D (n + r)

/-- Carrier-corrected adjacent difference for a sequence. -/
def correctedDiff (F c : ℕ → K) (n : ℕ) : K :=
  F (n + 1) - F n - (c (n + 1) - c n)

/-- A sequence invisible to adjacent differencing. -/
def ShiftInvariant (u : ℕ → K) : Prop :=
  ∀ n, u (n + 1) = u n

/-- The scalar spectral response of a finite shift filter at an eigenvalue. -/
def spectralResponse (support : Finset ℕ) (weight : ℕ → K)
    (theta : K) : K :=
  ∑ r ∈ support, weight r * theta ^ r

/-- The first-order shift filter `S - theta`. -/
def shiftFilter (theta : K) (D : ℕ → K) (n : ℕ) : K :=
  D (n + 1) - theta * D n

/-- Apply a list of first-order shift filters. -/
def applyShiftFilters : List K → (ℕ → K) → (ℕ → K)
  | [], D => D
  | theta :: roots, D => applyShiftFilters roots (shiftFilter theta D)

/-- The spectral response of an iterated annihilator filter. -/
def annihilatorResponse (roots : List K) (theta : K) : K :=
  (roots.map (fun root => theta - root)).prod

/-- The normalized iterated-annihilator projection at a target eigenvalue. -/
def annihilatorProject (roots : List K) (targetEig : K)
    (D : ℕ → K) (n : ℕ) : K :=
  applyShiftFilters roots D n / annihilatorResponse roots targetEig

/-- A first-order shift filter acts diagonally on a finite mode signal. -/
theorem shiftFilter_finiteModeSignal
    {ι : Type*} (modes : Finset ι)
    (coeff eig : ι → K) (theta : K) (n : ℕ) :
    shiftFilter theta (finiteModeSignal modes coeff eig) n =
      finiteModeSignal modes (fun i => coeff i * (eig i - theta)) eig n := by
  unfold shiftFilter finiteModeSignal
  rw [Finset.mul_sum]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [pow_succ]
  ring

/-- Iterated shift filters multiply each mode by their annihilator response. -/
theorem applyShiftFilters_finiteModeSignal
    {ι : Type*} (roots : List K) (modes : Finset ι)
    (coeff eig : ι → K) (n : ℕ) :
    applyShiftFilters roots (finiteModeSignal modes coeff eig) n =
      ∑ i ∈ modes,
        coeff i * eig i ^ n * annihilatorResponse roots (eig i) := by
  induction roots generalizing coeff with
  | nil =>
      simp [applyShiftFilters, finiteModeSignal, annihilatorResponse]
  | cons theta roots ih =>
      change
        applyShiftFilters roots (shiftFilter theta (finiteModeSignal modes coeff eig)) n =
          ∑ i ∈ modes,
            coeff i * eig i ^ n * annihilatorResponse (theta :: roots) (eig i)
      have hshift :
          shiftFilter theta (finiteModeSignal modes coeff eig) =
            finiteModeSignal modes (fun i => coeff i * (eig i - theta)) eig := by
        funext m
        exact shiftFilter_finiteModeSignal modes coeff eig theta m
      rw [hshift]
      rw [ih (coeff := fun i => coeff i * (eig i - theta))]
      apply Finset.sum_congr rfl
      intro i hi
      simp [annihilatorResponse]
      ring

/--
Concrete general annihilator extraction.

If the chosen roots kill every non-target eigenvalue and do not kill the
target eigenvalue, then the normalized iterated shift filter extracts the
target mode.
-/
theorem annihilatorProject_eq_mode
    {ι : Type*}
    (modes : Finset ι) (roots : List K)
    (coeff eig : ι → K) (target : ι)
    {D : ℕ → K}
    (hD : ∀ n, D n = finiteModeSignal modes coeff eig n)
    (hkill : ∀ i ∈ modes, i ≠ target →
      annihilatorResponse roots (eig i) = 0)
    (htarget_nonzero : annihilatorResponse roots (eig target) ≠ 0)
    (htarget : target ∈ modes) (n : ℕ) :
    annihilatorProject roots (eig target) D n =
      coeff target * eig target ^ n := by
  unfold annihilatorProject
  have hfilter :
      applyShiftFilters roots D n =
        ∑ i ∈ modes,
          coeff i * eig i ^ n * annihilatorResponse roots (eig i) := by
    have hDfun : D = finiteModeSignal modes coeff eig := by
      funext m
      exact hD m
    rw [hDfun]
    exact applyShiftFilters_finiteModeSignal roots modes coeff eig n
  rw [hfilter]
  have hsum :
      (∑ i ∈ modes,
          coeff i * eig i ^ n * annihilatorResponse roots (eig i)) =
        coeff target * eig target ^ n *
          annihilatorResponse roots (eig target) := by
    exact Finset.sum_eq_single_of_mem
      (s := modes)
      (f := fun i => coeff i * eig i ^ n * annihilatorResponse roots (eig i))
      target htarget (by
        intro i hi hne
        change coeff i * eig i ^ n * annihilatorResponse roots (eig i) = 0
        rw [hkill i hi hne]
        simp)
  rw [hsum]
  field_simp [htarget_nonzero]

/--
General finite-mode extraction.

If `D n` is a finite spectral sum and a finite shift filter has Kronecker-delta
response on the listed eigenvalues, then that filter extracts the selected
mode exactly.
-/
theorem finiteShiftProject_eq_mode_of_response
    {ι : Type*} [DecidableEq ι]
    (modes : Finset ι) (support : Finset ℕ)
    (coeff eig : ι → K) (target : ι) (weight : ℕ → K)
    {D : ℕ → K}
    (hD : ∀ n, D n = finiteModeSignal modes coeff eig n)
    (hresp : ∀ i ∈ modes,
      spectralResponse support weight (eig i) = if i = target then 1 else 0)
    (htarget : target ∈ modes) (n : ℕ) :
    finiteShiftProject support weight D n = coeff target * eig target ^ n := by
  have hexpand :
      finiteShiftProject support weight D n =
        ∑ i ∈ modes,
          coeff i * eig i ^ n * spectralResponse support weight (eig i) := by
    calc
      finiteShiftProject support weight D n
          = ∑ r ∈ support,
              weight r * (∑ i ∈ modes, coeff i * eig i ^ (n + r)) := by
            simp [finiteShiftProject, finiteModeSignal, hD]
      _ = ∑ r ∈ support, ∑ i ∈ modes,
              weight r * (coeff i * eig i ^ (n + r)) := by
            apply Finset.sum_congr rfl
            intro r hr
            rw [Finset.mul_sum]
      _ = ∑ i ∈ modes, ∑ r ∈ support,
              weight r * (coeff i * eig i ^ (n + r)) := by
            rw [Finset.sum_comm]
      _ = ∑ i ∈ modes,
              coeff i * eig i ^ n * (∑ r ∈ support, weight r * eig i ^ r) := by
            apply Finset.sum_congr rfl
            intro i hi
            calc
              ∑ r ∈ support, weight r * (coeff i * eig i ^ (n + r))
                  = ∑ r ∈ support,
                      coeff i * eig i ^ n * (weight r * eig i ^ r) := by
                    apply Finset.sum_congr rfl
                    intro r hr
                    rw [pow_add]
                    ring
              _ = coeff i * eig i ^ n *
                    (∑ r ∈ support, weight r * eig i ^ r) := by
                    rw [Finset.mul_sum]
      _ = ∑ i ∈ modes,
              coeff i * eig i ^ n * spectralResponse support weight (eig i) := by
            simp [spectralResponse]
  rw [hexpand]
  calc
    ∑ i ∈ modes, coeff i * eig i ^ n *
        spectralResponse support weight (eig i)
        = coeff target * eig target ^ n *
            spectralResponse support weight (eig target) := by
          exact Finset.sum_eq_single_of_mem
            (s := modes)
            (f := fun i => coeff i * eig i ^ n *
              spectralResponse support weight (eig i))
            target htarget (by
              intro i hi hne
              change coeff i * eig i ^ n *
                spectralResponse support weight (eig i) = 0
              rw [hresp i hi]
              simp [hne])
    _ = coeff target * eig target ^ n := by
          rw [hresp target htarget]
          simp

/-- Vandermonde/Lagrange denominator for the target eigenvalue. -/
def lagrangeDenom {ι : Type*} [DecidableEq ι] (modes : Finset ι)
    (eig : ι → K) (target : ι) : K :=
  (modes.erase target).prod (fun j => eig target - eig j)

/--
The normalized Lagrange response polynomial evaluated at `theta`.

This is the spectral-side object whose coefficients can be used as shift-filter
weights.
-/
def lagrangeResponse {ι : Type*} [DecidableEq ι] (modes : Finset ι)
    (eig : ι → K) (target : ι) (theta : K) : K :=
  (modes.erase target).prod (fun j => theta - eig j) /
    lagrangeDenom modes eig target

/-- The Lagrange denominator is nonzero when the target eigenvalue is separated. -/
theorem lagrangeDenom_ne_zero
    {ι : Type*} [DecidableEq ι] (modes : Finset ι)
    (eig : ι → K) (target : ι)
    (hsep : ∀ j ∈ modes, j ≠ target → eig target - eig j ≠ 0) :
    lagrangeDenom modes eig target ≠ 0 := by
  unfold lagrangeDenom
  rw [Finset.prod_ne_zero_iff]
  intro j hj
  rcases Finset.mem_erase.mp hj with ⟨hjt, hjmodes⟩
  exact hsep j hjmodes hjt

/-- The Lagrange response is one at the target eigenvalue. -/
theorem lagrangeResponse_self
    {ι : Type*} [DecidableEq ι] (modes : Finset ι)
    (eig : ι → K) (target : ι)
    (hsep : ∀ j ∈ modes, j ≠ target → eig target - eig j ≠ 0) :
    lagrangeResponse modes eig target (eig target) = 1 := by
  unfold lagrangeResponse
  exact div_self (lagrangeDenom_ne_zero modes eig target hsep)

/-- The Lagrange response vanishes at every other listed eigenvalue. -/
theorem lagrangeResponse_other
    {ι : Type*} [DecidableEq ι] (modes : Finset ι)
    (eig : ι → K) (target i : ι)
    (hi : i ∈ modes) (hne : i ≠ target) :
    lagrangeResponse modes eig target (eig i) = 0 := by
  unfold lagrangeResponse
  have hi_erase : i ∈ modes.erase target := Finset.mem_erase.mpr ⟨hne, hi⟩
  have hnum : (modes.erase target).prod (fun j => eig i - eig j) = 0 :=
    Finset.prod_eq_zero (s := modes.erase target)
      (f := fun j => eig i - eig j) (i := i) hi_erase (by ring)
  rw [hnum]
  simp

/-- The Lagrange response has Kronecker-delta values on the listed modes. -/
theorem lagrangeResponse_delta
    {ι : Type*} [DecidableEq ι] (modes : Finset ι)
    (eig : ι → K) (target i : ι) (hi : i ∈ modes)
    (hsep : ∀ j ∈ modes, j ≠ target → eig target - eig j ≠ 0) :
    lagrangeResponse modes eig target (eig i) =
      if i = target then 1 else 0 := by
  by_cases h : i = target
  · subst i
    rw [if_pos rfl]
    exact lagrangeResponse_self modes eig target hsep
  · rw [if_neg h]
    exact lagrangeResponse_other modes eig target i hi h

/--
General finite-mode extraction using a Lagrange/Vandermonde spectral response.

The concrete shift weights may come from expanding the Lagrange response
polynomial.  Lean only needs the spectral response equality on the finite list
of eigenvalues.
-/
theorem finiteShiftProject_eq_mode_of_lagrange_response
    {ι : Type*} [DecidableEq ι]
    (modes : Finset ι) (support : Finset ℕ)
    (coeff eig : ι → K) (target : ι) (weight : ℕ → K)
    {D : ℕ → K}
    (hD : ∀ n, D n = finiteModeSignal modes coeff eig n)
    (hweights : ∀ i ∈ modes,
      spectralResponse support weight (eig i) =
        lagrangeResponse modes eig target (eig i))
    (hsep : ∀ j ∈ modes, j ≠ target → eig target - eig j ≠ 0)
    (htarget : target ∈ modes) (n : ℕ) :
    finiteShiftProject support weight D n = coeff target * eig target ^ n := by
  apply finiteShiftProject_eq_mode_of_response
    (modes := modes) (support := support) (coeff := coeff) (eig := eig)
    (target := target) (weight := weight) (D := D) hD
  · intro i hi
    rw [hweights i hi]
    exact lagrangeResponse_delta modes eig target i hi hsep
  · exact htarget

/-! ## Constructive separated-mode annihilator -/

/-- The explicit annihilator roots: every listed eigenvalue except the target. -/
noncomputable def otherEigenvalues {ι : Type*} [DecidableEq ι]
    (modes : Finset ι) (eig : ι → K) (target : ι) : List K :=
  (modes.erase target).toList.map eig

/-- The full annihilator roots: every listed eigenvalue. -/
noncomputable def allEigenvalues {ι : Type*}
    (modes : Finset ι) (eig : ι → K) : List K :=
  modes.toList.map eig

/-- The explicit non-target annihilator kills every non-target listed mode. -/
theorem annihilatorResponse_otherEigenvalues_kill
    {ι : Type*} [DecidableEq ι]
    (modes : Finset ι) (eig : ι → K) (target i : ι)
    (hi : i ∈ modes) (hne : i ≠ target) :
    annihilatorResponse (otherEigenvalues modes eig target) (eig i) = 0 := by
  unfold annihilatorResponse otherEigenvalues
  apply List.prod_eq_zero
  apply List.mem_map.mpr
  refine ⟨eig i, ?_, sub_self (eig i)⟩
  apply List.mem_map.mpr
  exact ⟨i, Finset.mem_toList.mpr (Finset.mem_erase.mpr ⟨hne, hi⟩), rfl⟩

/--
The explicit non-target annihilator is nonzero on the target exactly when the
target eigenvalue is separated from every other listed eigenvalue.
-/
theorem annihilatorResponse_otherEigenvalues_target_ne_zero
    {ι : Type*} [DecidableEq ι]
    (modes : Finset ι) (eig : ι → K) (target : ι)
    (hsep : ∀ j ∈ modes, j ≠ target → eig target - eig j ≠ 0) :
    annihilatorResponse (otherEigenvalues modes eig target) (eig target) ≠ 0 := by
  unfold annihilatorResponse otherEigenvalues
  apply List.prod_ne_zero
  intro hmem
  rcases List.mem_map.mp hmem with ⟨root, hroot, hzero⟩
  rcases List.mem_map.mp hroot with ⟨j, hjlist, hroot_eq⟩
  have hjerase : j ∈ modes.erase target := Finset.mem_toList.mp hjlist
  rcases Finset.mem_erase.mp hjerase with ⟨hjt, hjmodes⟩
  have hnonzero := hsep j hjmodes hjt
  rw [← hroot_eq] at hzero
  exact hnonzero hzero

/-- The full annihilator kills every listed mode. -/
theorem annihilatorResponse_allEigenvalues_eq_zero
    {ι : Type*} (modes : Finset ι) (eig : ι → K)
    (i : ι) (hi : i ∈ modes) :
    annihilatorResponse (allEigenvalues modes eig) (eig i) = 0 := by
  unfold annihilatorResponse allEigenvalues
  apply List.prod_eq_zero
  apply List.mem_map.mpr
  refine ⟨eig i, ?_, sub_self (eig i)⟩
  apply List.mem_map.mpr
  exact ⟨i, Finset.mem_toList.mpr hi, rfl⟩

/--
The full spectral annihilator kills any finite-mode signal.

This is the n-mode recurrence in factored shift-filter form: applying
`∏_i (S - eig i)` to a finite spectral signal gives zero.
-/
theorem applyShiftFilters_allEigenvalues_finiteModeSignal_eq_zero
    {ι : Type*} (modes : Finset ι)
    (coeff eig : ι → K) (n : ℕ) :
    applyShiftFilters (allEigenvalues modes eig)
        (finiteModeSignal modes coeff eig) n = 0 := by
  rw [applyShiftFilters_finiteModeSignal]
  apply Finset.sum_eq_zero
  intro i hi
  rw [annihilatorResponse_allEigenvalues_eq_zero modes eig i hi]
  simp

/-! ## Gauge invariance and the unit-mode obstruction -/

/--
Adding a shift-invariant sequence to the observation does not change the
carrier-corrected adjacent difference.
-/
theorem correctedDiff_add_shiftInvariant_observation
    {F c u : ℕ → K} (hu : ShiftInvariant u) (n : ℕ) :
    correctedDiff (fun k => F k + u k) c n = correctedDiff F c n := by
  unfold correctedDiff
  change F (n + 1) + u (n + 1) - (F n + u n) - (c (n + 1) - c n) =
    F (n + 1) - F n - (c (n + 1) - c n)
  rw [hu n]
  abel

/--
Adding a shift-invariant sequence to the carrier does not change the
carrier-corrected adjacent difference.
-/
theorem correctedDiff_add_shiftInvariant_carrier
    {F c u : ℕ → K} (hu : ShiftInvariant u) (n : ℕ) :
    correctedDiff F (fun k => c k + u k) n = correctedDiff F c n := by
  unfold correctedDiff
  change F (n + 1) - F n - ((c (n + 1) + u (n + 1)) - (c n + u n)) =
    F (n + 1) - F n - (c (n + 1) - c n)
  rw [hu n]
  abel

/--
Adding the same sequence to the observation and the carrier is a pure gauge
change: the corrected observable is unchanged.
-/
theorem correctedDiff_gauge_same_add
    {F c u : ℕ → K} (n : ℕ) :
    correctedDiff (fun k => F k + u k) (fun k => c k + u k) n =
      correctedDiff F c n := by
  unfold correctedDiff
  change F (n + 1) + u (n + 1) - (F n + u n)
      - ((c (n + 1) + u (n + 1)) - (c n + u n)) =
    F (n + 1) - F n - (c (n + 1) - c n)
  abel

/-- A pure unit eigenmode is killed by adjacent differencing. -/
theorem shiftFilter_unitMode_eq_zero (a : K) (n : ℕ) :
    shiftFilter (1 : K) (fun k : ℕ => a * (1 : K) ^ k) n = 0 := by
  unfold shiftFilter
  simp

/--
Carrier cancellation for an observation whose non-carrier part is a finite
spectral signal.

The adjacent corrected difference multiplies each hidden mode by its spectral
gap `eig i - 1`.
-/
theorem correctedDiff_finiteModeSignal
    {ι : Type*} (modes : Finset ι)
    (coeff eig : ι → K) {F c : ℕ → K}
    (hF : ∀ n, F n = finiteModeSignal modes coeff eig n + c n) (n : ℕ) :
    correctedDiff F c n =
      finiteModeSignal modes (fun i => coeff i * (eig i - 1)) eig n := by
  have hcancel :
      correctedDiff F c n = shiftFilter (1 : K) (finiteModeSignal modes coeff eig) n := by
    unfold correctedDiff shiftFilter
    rw [hF (n + 1), hF n]
    ring
  rw [hcancel]
  exact shiftFilter_finiteModeSignal modes coeff eig (1 : K) n

/--
The full spectral annihilator kills a carrier-corrected finite-mode
observation.

This is the general n-mode version of the second- and third-order recurrence
proved explicitly in `TwoModeExtraction` and `ThreeModeExtraction`, but kept in
factored shift-filter form.
-/
theorem applyShiftFilters_allEigenvalues_correctedDiff_eq_zero
    {ι : Type*} (modes : Finset ι)
    (coeff eig : ι → K) {F c : ℕ → K}
    (hF : ∀ n, F n = finiteModeSignal modes coeff eig n + c n) (n : ℕ) :
    applyShiftFilters (allEigenvalues modes eig) (correctedDiff F c) n = 0 := by
  have hD :
      correctedDiff F c =
        finiteModeSignal modes (fun i => coeff i * (eig i - 1)) eig := by
    funext k
    exact correctedDiff_finiteModeSignal modes coeff eig hF k
  rw [hD]
  exact applyShiftFilters_allEigenvalues_finiteModeSignal_eq_zero
    modes (fun i => coeff i * (eig i - 1)) eig n

/--
Observation-level finite-mode extraction.

If `F` is a finite spectral signal plus carrier `c`, then a finite shift filter
with Kronecker-delta spectral response extracts the selected corrected mode
from the carrier-cancelled adjacent difference.
-/
theorem finiteShiftProject_correctedDiff_eq_mode_of_response
    {ι : Type*} [DecidableEq ι]
    (modes : Finset ι) (support : Finset ℕ)
    (coeff eig : ι → K) (target : ι) (weight : ℕ → K)
    {F c : ℕ → K}
    (hF : ∀ n, F n = finiteModeSignal modes coeff eig n + c n)
    (hresp : ∀ i ∈ modes,
      spectralResponse support weight (eig i) = if i = target then 1 else 0)
    (htarget : target ∈ modes) (n : ℕ) :
    finiteShiftProject support weight (correctedDiff F c) n =
      coeff target * (eig target - 1) * eig target ^ n := by
  apply finiteShiftProject_eq_mode_of_response
    (modes := modes) (support := support)
    (coeff := fun i => coeff i * (eig i - 1)) (eig := eig)
    (target := target) (weight := weight) (D := correctedDiff F c)
  · intro k
    exact correctedDiff_finiteModeSignal modes coeff eig hF k
  · exact hresp
  · exact htarget

/--
The corrected observation-level projection of a unit eigenvalue is zero before
normalization.  This is the formal obstruction behind the non-unit hypothesis
in the recovery theorem.
-/
theorem finiteShiftProject_correctedDiff_eq_zero_of_target_unit
    {ι : Type*} [DecidableEq ι]
    (modes : Finset ι) (support : Finset ℕ)
    (coeff eig : ι → K) (target : ι) (weight : ℕ → K)
    {F c : ℕ → K}
    (hF : ∀ n, F n = finiteModeSignal modes coeff eig n + c n)
    (hresp : ∀ i ∈ modes,
      spectralResponse support weight (eig i) = if i = target then 1 else 0)
    (htarget : target ∈ modes)
    (htarget_unit : eig target = 1) (n : ℕ) :
    finiteShiftProject support weight (correctedDiff F c) n = 0 := by
  rw [finiteShiftProject_correctedDiff_eq_mode_of_response
    (modes := modes) (support := support) (coeff := coeff) (eig := eig)
    (target := target) (weight := weight) (F := F) (c := c)
    hF hresp htarget n]
  rw [htarget_unit]
  simp

/--
Constructive separated-mode recovery by the explicit annihilator filter.

The roots are exactly the non-target eigenvalues, so no external shift weights
are assumed.  The theorem recovers the carrier-corrected target mode from the
observation.
-/
theorem annihilatorProject_correctedDiff_eq_mode_of_separated
    {ι : Type*} [DecidableEq ι]
    (modes : Finset ι) (coeff eig : ι → K) (target : ι)
    {F c : ℕ → K}
    (hF : ∀ n, F n = finiteModeSignal modes coeff eig n + c n)
    (hsep : ∀ j ∈ modes, j ≠ target → eig target - eig j ≠ 0)
    (htarget : target ∈ modes) (n : ℕ) :
    annihilatorProject (otherEigenvalues modes eig target) (eig target)
        (correctedDiff F c) n =
      coeff target * (eig target - 1) * eig target ^ n := by
  exact annihilatorProject_eq_mode
    (modes := modes) (roots := otherEigenvalues modes eig target)
    (coeff := fun i => coeff i * (eig i - 1)) (eig := eig)
    (target := target) (D := correctedDiff F c)
    (by
      intro k
      exact correctedDiff_finiteModeSignal modes coeff eig hF k)
    (by
      intro i hi hne
      exact annihilatorResponse_otherEigenvalues_kill modes eig target i hi hne)
    (annihilatorResponse_otherEigenvalues_target_ne_zero modes eig target hsep)
    htarget n

/--
Normalized constructive separated-mode recovery.

For a separated non-unit target eigenvalue, the explicit annihilator filter
recovers the original un-differenced target mode after division by the target
spectral gap.
-/
theorem normalizedAnnihilatorProject_correctedDiff_eq_mode_of_separated
    {ι : Type*} [DecidableEq ι]
    (modes : Finset ι) (coeff eig : ι → K) (target : ι)
    {F c : ℕ → K}
    (hF : ∀ n, F n = finiteModeSignal modes coeff eig n + c n)
    (hsep : ∀ j ∈ modes, j ≠ target → eig target - eig j ≠ 0)
    (htarget : target ∈ modes)
    (htarget_gap : eig target - 1 ≠ 0) (n : ℕ) :
    annihilatorProject (otherEigenvalues modes eig target) (eig target)
        (correctedDiff F c) n / (eig target - 1) =
      coeff target * eig target ^ n := by
  rw [annihilatorProject_correctedDiff_eq_mode_of_separated
    (modes := modes) (coeff := coeff) (eig := eig) (target := target)
    (F := F) (c := c) hF hsep htarget n]
  calc
    coeff target * (eig target - 1) * eig target ^ n / (eig target - 1)
        = (coeff target * eig target ^ n) * (eig target - 1) / (eig target - 1) := by
            ring
    _ = coeff target * eig target ^ n := by
            exact mul_div_cancel_right₀ (coeff target * eig target ^ n) htarget_gap

/--
The constructively extracted corrected component is a pure shift eigenmode.

This upgrades exact recovery into a dynamics statement: after carrier
correction and annihilator extraction, the resulting sequence is killed by
`S - eig target`.
-/
theorem annihilatorProject_correctedDiff_shiftFilter_eq_zero_of_separated
    {ι : Type*} [DecidableEq ι]
    (modes : Finset ι) (coeff eig : ι → K) (target : ι)
    {F c : ℕ → K}
    (hF : ∀ n, F n = finiteModeSignal modes coeff eig n + c n)
    (hsep : ∀ j ∈ modes, j ≠ target → eig target - eig j ≠ 0)
    (htarget : target ∈ modes) (n : ℕ) :
    shiftFilter (eig target)
      (fun k =>
        annihilatorProject (otherEigenvalues modes eig target) (eig target)
          (correctedDiff F c) k) n = 0 := by
  unfold shiftFilter
  change
    annihilatorProject (otherEigenvalues modes eig target) (eig target)
        (correctedDiff F c) (n + 1)
      - eig target *
        annihilatorProject (otherEigenvalues modes eig target) (eig target)
          (correctedDiff F c) n = 0
  rw [annihilatorProject_correctedDiff_eq_mode_of_separated
    (modes := modes) (coeff := coeff) (eig := eig) (target := target)
    (F := F) (c := c) hF hsep htarget (n + 1)]
  rw [annihilatorProject_correctedDiff_eq_mode_of_separated
    (modes := modes) (coeff := coeff) (eig := eig) (target := target)
    (F := F) (c := c) hF hsep htarget n]
  rw [pow_succ]
  ring

/--
The normalized extracted component is a pure shift eigenmode.
-/
theorem normalizedAnnihilatorProject_correctedDiff_shiftFilter_eq_zero_of_separated
    {ι : Type*} [DecidableEq ι]
    (modes : Finset ι) (coeff eig : ι → K) (target : ι)
    {F c : ℕ → K}
    (hF : ∀ n, F n = finiteModeSignal modes coeff eig n + c n)
    (hsep : ∀ j ∈ modes, j ≠ target → eig target - eig j ≠ 0)
    (htarget : target ∈ modes)
    (htarget_gap : eig target - 1 ≠ 0) (n : ℕ) :
    shiftFilter (eig target)
      (fun k =>
        annihilatorProject (otherEigenvalues modes eig target) (eig target)
          (correctedDiff F c) k / (eig target - 1)) n = 0 := by
  unfold shiftFilter
  change
    annihilatorProject (otherEigenvalues modes eig target) (eig target)
        (correctedDiff F c) (n + 1) / (eig target - 1)
      - eig target *
        (annihilatorProject (otherEigenvalues modes eig target) (eig target)
          (correctedDiff F c) n / (eig target - 1)) = 0
  rw [normalizedAnnihilatorProject_correctedDiff_eq_mode_of_separated
    (modes := modes) (coeff := coeff) (eig := eig) (target := target)
    (F := F) (c := c) hF hsep htarget htarget_gap (n + 1)]
  rw [normalizedAnnihilatorProject_correctedDiff_eq_mode_of_separated
    (modes := modes) (coeff := coeff) (eig := eig) (target := target)
    (F := F) (c := c) hF hsep htarget htarget_gap n]
  rw [pow_succ]
  ring

/--
Modal reconstruction of the corrected observable.

For a pairwise separated finite spectrum, the carrier-corrected observation is
the sum of its constructively extracted corrected modes.
-/
theorem correctedDiff_eq_sum_annihilatorProjects_of_separated
    {ι : Type*} [DecidableEq ι]
    (modes : Finset ι) (coeff eig : ι → K)
    {F c : ℕ → K}
    (hF : ∀ n, F n = finiteModeSignal modes coeff eig n + c n)
    (hsep : ∀ i ∈ modes, ∀ j ∈ modes, j ≠ i → eig i - eig j ≠ 0)
    (n : ℕ) :
    correctedDiff F c n =
      ∑ i ∈ modes,
        annihilatorProject (otherEigenvalues modes eig i) (eig i)
          (correctedDiff F c) n := by
  rw [correctedDiff_finiteModeSignal modes coeff eig hF n]
  unfold finiteModeSignal
  apply Finset.sum_congr rfl
  intro i hi
  exact (annihilatorProject_correctedDiff_eq_mode_of_separated
    (modes := modes) (coeff := coeff) (eig := eig) (target := i)
    (F := F) (c := c) hF (hsep i hi) hi n).symm

/--
Modal reconstruction of the original finite spectral signal.

When every listed mode is non-unit, the sum of normalized extracted modes
reconstructs the original finite spectral signal.
-/
theorem finiteModeSignal_eq_sum_normalizedAnnihilatorProjects_of_separated_nonunit
    {ι : Type*} [DecidableEq ι]
    (modes : Finset ι) (coeff eig : ι → K)
    {F c : ℕ → K}
    (hF : ∀ n, F n = finiteModeSignal modes coeff eig n + c n)
    (hsep : ∀ i ∈ modes, ∀ j ∈ modes, j ≠ i → eig i - eig j ≠ 0)
    (hgap : ∀ i ∈ modes, eig i - 1 ≠ 0)
    (n : ℕ) :
    finiteModeSignal modes coeff eig n =
      ∑ i ∈ modes,
        annihilatorProject (otherEigenvalues modes eig i) (eig i)
          (correctedDiff F c) n / (eig i - 1) := by
  unfold finiteModeSignal
  apply Finset.sum_congr rfl
  intro i hi
  exact (normalizedAnnihilatorProject_correctedDiff_eq_mode_of_separated
    (modes := modes) (coeff := coeff) (eig := eig) (target := i)
    (F := F) (c := c) hF (hsep i hi) hi (hgap i hi) n).symm

/--
Coefficient identifiability for a fixed separated non-unit spectrum.

If the same carrier-augmented observation admits two finite-mode decompositions
over the same eigenvalues, then the coefficient of each separated non-unit
target mode is unique.
-/
theorem coefficient_unique_of_same_carrier_decomposition
    {ι : Type*}
    (modes : Finset ι) (coeff₁ coeff₂ eig : ι → K) (target : ι)
    {F c : ℕ → K}
    (hF₁ : ∀ n, F n = finiteModeSignal modes coeff₁ eig n + c n)
    (hF₂ : ∀ n, F n = finiteModeSignal modes coeff₂ eig n + c n)
    (hsep : ∀ j ∈ modes, j ≠ target → eig target - eig j ≠ 0)
    (htarget : target ∈ modes)
    (htarget_gap : eig target - 1 ≠ 0) :
    coeff₁ target = coeff₂ target := by
  classical
  have h₁ := normalizedAnnihilatorProject_correctedDiff_eq_mode_of_separated
    (modes := modes) (coeff := coeff₁) (eig := eig) (target := target)
    (F := F) (c := c) hF₁ hsep htarget htarget_gap 0
  have h₂ := normalizedAnnihilatorProject_correctedDiff_eq_mode_of_separated
    (modes := modes) (coeff := coeff₂) (eig := eig) (target := target)
    (F := F) (c := c) hF₂ hsep htarget htarget_gap 0
  have hmode : coeff₁ target * eig target ^ 0 = coeff₂ target * eig target ^ 0 :=
    h₁.symm.trans h₂
  simpa using hmode

/--
Coefficient identifiability depends only on the corrected observable.

Even if the raw observations and carriers differ, separated non-unit target
coefficients are unique whenever their carrier-corrected adjacent differences
agree pointwise.
-/
theorem coefficient_unique_of_same_correctedDiff_decomposition
    {ι : Type*}
    (modes : Finset ι) (coeff₁ coeff₂ eig : ι → K) (target : ι)
    {F₁ c₁ F₂ c₂ : ℕ → K}
    (hF₁ : ∀ n, F₁ n = finiteModeSignal modes coeff₁ eig n + c₁ n)
    (hF₂ : ∀ n, F₂ n = finiteModeSignal modes coeff₂ eig n + c₂ n)
    (hcorrected : ∀ n, correctedDiff F₁ c₁ n = correctedDiff F₂ c₂ n)
    (hsep : ∀ j ∈ modes, j ≠ target → eig target - eig j ≠ 0)
    (htarget : target ∈ modes)
    (htarget_gap : eig target - 1 ≠ 0) :
    coeff₁ target = coeff₂ target := by
  classical
  have h₁ := normalizedAnnihilatorProject_correctedDiff_eq_mode_of_separated
    (modes := modes) (coeff := coeff₁) (eig := eig) (target := target)
    (F := F₁) (c := c₁) hF₁ hsep htarget htarget_gap 0
  have h₂ := normalizedAnnihilatorProject_correctedDiff_eq_mode_of_separated
    (modes := modes) (coeff := coeff₂) (eig := eig) (target := target)
    (F := F₂) (c := c₂) hF₂ hsep htarget htarget_gap 0
  have hD : correctedDiff F₁ c₁ = correctedDiff F₂ c₂ := by
    funext n
    exact hcorrected n
  rw [hD] at h₁
  have hmode : coeff₁ target * eig target ^ 0 = coeff₂ target * eig target ^ 0 :=
    h₁.symm.trans h₂
  simpa using hmode

/--
Gauge-equivalent carriers give the same identifiable coefficients.

If two decompositions of the same observation use carriers differing by a
shift-invariant sequence, then every separated non-unit target coefficient is
unchanged.
-/
theorem coefficient_unique_of_shiftInvariant_carrier_decomposition
    {ι : Type*}
    (modes : Finset ι) (coeff₁ coeff₂ eig : ι → K) (target : ι)
    {F c u : ℕ → K}
    (hF₁ : ∀ n, F n = finiteModeSignal modes coeff₁ eig n + c n)
    (hF₂ : ∀ n, F n = finiteModeSignal modes coeff₂ eig n + (c n + u n))
    (hu : ShiftInvariant u)
    (hsep : ∀ j ∈ modes, j ≠ target → eig target - eig j ≠ 0)
    (htarget : target ∈ modes)
    (htarget_gap : eig target - 1 ≠ 0) :
    coeff₁ target = coeff₂ target := by
  apply coefficient_unique_of_same_correctedDiff_decomposition
    (modes := modes) (coeff₁ := coeff₁) (coeff₂ := coeff₂) (eig := eig)
    (target := target) (F₁ := F) (c₁ := c)
    (F₂ := F) (c₂ := fun n => c n + u n)
  · exact hF₁
  · exact hF₂
  · intro n
    exact (correctedDiff_add_shiftInvariant_carrier
      (F := F) (c := c) (u := u) hu n).symm
  · exact hsep
  · exact htarget
  · exact htarget_gap

/--
Simultaneous coefficient identifiability on all observable modes.

If every listed eigenvalue is separated from every other listed eigenvalue and
no listed eigenvalue is fixed by the unit shift, then two decompositions with
the same corrected observable agree on all listed coefficients.
-/
theorem coefficients_unique_on_modes_of_same_correctedDiff_decomposition
    {ι : Type*}
    (modes : Finset ι) (coeff₁ coeff₂ eig : ι → K)
    {F₁ c₁ F₂ c₂ : ℕ → K}
    (hF₁ : ∀ n, F₁ n = finiteModeSignal modes coeff₁ eig n + c₁ n)
    (hF₂ : ∀ n, F₂ n = finiteModeSignal modes coeff₂ eig n + c₂ n)
    (hcorrected : ∀ n, correctedDiff F₁ c₁ n = correctedDiff F₂ c₂ n)
    (hsep : ∀ i ∈ modes, ∀ j ∈ modes, j ≠ i → eig i - eig j ≠ 0)
    (hgap : ∀ i ∈ modes, eig i - 1 ≠ 0) :
    ∀ i ∈ modes, coeff₁ i = coeff₂ i := by
  intro i hi
  exact coefficient_unique_of_same_correctedDiff_decomposition
    (modes := modes) (coeff₁ := coeff₁) (coeff₂ := coeff₂) (eig := eig)
    (target := i) (F₁ := F₁) (c₁ := c₁) (F₂ := F₂) (c₂ := c₂)
    hF₁ hF₂ hcorrected (hsep i hi) hi (hgap i hi)

/--
Zero corrected observable has no separated non-unit spectral content.

If a carrier-corrected finite-mode observation is identically zero, then every
separated non-unit target coefficient is zero.
-/
theorem coefficient_eq_zero_of_correctedDiff_eq_zero
    {ι : Type*}
    (modes : Finset ι) (coeff eig : ι → K) (target : ι)
    {F c : ℕ → K}
    (hF : ∀ n, F n = finiteModeSignal modes coeff eig n + c n)
    (hzero : ∀ n, correctedDiff F c n = 0)
    (hsep : ∀ j ∈ modes, j ≠ target → eig target - eig j ≠ 0)
    (htarget : target ∈ modes)
    (htarget_gap : eig target - 1 ≠ 0) :
    coeff target = 0 := by
  classical
  have hzero_decomp :
      ∀ n, F n = finiteModeSignal modes (fun _ : ι => (0 : K)) eig n + F n := by
    intro n
    simp [finiteModeSignal]
  have hcorrected : ∀ n, correctedDiff F c n = correctedDiff F F n := by
    intro n
    rw [hzero n]
    unfold correctedDiff
    ring
  simpa using
    coefficient_unique_of_same_correctedDiff_decomposition
      (modes := modes) (coeff₁ := coeff) (coeff₂ := fun _ : ι => (0 : K))
      (eig := eig) (target := target) (F₁ := F) (c₁ := c)
      (F₂ := F) (c₂ := F)
      hF hzero_decomp hcorrected hsep htarget htarget_gap

/--
Kernel theorem for the observable finite spectrum.

When all listed eigenvalues are pairwise separated and non-unit, an identically
zero corrected observable forces all listed coefficients to vanish.
-/
theorem coefficients_eq_zero_on_modes_of_correctedDiff_eq_zero
    {ι : Type*}
    (modes : Finset ι) (coeff eig : ι → K)
    {F c : ℕ → K}
    (hF : ∀ n, F n = finiteModeSignal modes coeff eig n + c n)
    (hzero : ∀ n, correctedDiff F c n = 0)
    (hsep : ∀ i ∈ modes, ∀ j ∈ modes, j ≠ i → eig i - eig j ≠ 0)
    (hgap : ∀ i ∈ modes, eig i - 1 ≠ 0) :
    ∀ i ∈ modes, coeff i = 0 := by
  intro i hi
  exact coefficient_eq_zero_of_correctedDiff_eq_zero
    (modes := modes) (coeff := coeff) (eig := eig) (target := i)
    (F := F) (c := c) hF hzero (hsep i hi) hi (hgap i hi)

/-- Finite-mode signals agree when their coefficients agree on the listed modes. -/
theorem finiteModeSignal_eq_of_coeff_eq_on_modes
    {ι : Type*} (modes : Finset ι)
    (coeff₁ coeff₂ eig : ι → K)
    (hcoeff : ∀ i ∈ modes, coeff₁ i = coeff₂ i) (n : ℕ) :
    finiteModeSignal modes coeff₁ eig n =
      finiteModeSignal modes coeff₂ eig n := by
  unfold finiteModeSignal
  apply Finset.sum_congr rfl
  intro i hi
  rw [hcoeff i hi]

/--
Only non-unit coefficients are visible to carrier-corrected adjacent
differencing.

If two decompositions have the same carrier and agree on every listed
non-unit coefficient, then their corrected observables are identical. Unit
eigenvalue coefficients may change without being seen.
-/
theorem correctedDiff_eq_of_coeff_eq_on_nonunit_modes
    {ι : Type*} (modes : Finset ι)
    (coeff₁ coeff₂ eig : ι → K)
    {F₁ F₂ c : ℕ → K}
    (hF₁ : ∀ n, F₁ n = finiteModeSignal modes coeff₁ eig n + c n)
    (hF₂ : ∀ n, F₂ n = finiteModeSignal modes coeff₂ eig n + c n)
    (hcoeff : ∀ i ∈ modes, eig i - 1 ≠ 0 → coeff₁ i = coeff₂ i) :
    ∀ n, correctedDiff F₁ c n = correctedDiff F₂ c n := by
  intro n
  rw [correctedDiff_finiteModeSignal modes coeff₁ eig hF₁ n]
  rw [correctedDiff_finiteModeSignal modes coeff₂ eig hF₂ n]
  apply finiteModeSignal_eq_of_coeff_eq_on_modes
  intro i hi
  by_cases hgap : eig i - 1 = 0
  · rw [hgap]
    ring
  · rw [hcoeff i hi hgap]

/--
Only non-unit coefficients are visible, independent of carrier choice.

If two carrier-augmented decompositions agree on every listed non-unit
coefficient, then their corrected observables are identical even when the raw
observations and carriers differ.
-/
theorem correctedDiff_eq_of_coeff_eq_on_nonunit_modes_of_decompositions
    {ι : Type*} (modes : Finset ι)
    (coeff₁ coeff₂ eig : ι → K)
    {F₁ c₁ F₂ c₂ : ℕ → K}
    (hF₁ : ∀ n, F₁ n = finiteModeSignal modes coeff₁ eig n + c₁ n)
    (hF₂ : ∀ n, F₂ n = finiteModeSignal modes coeff₂ eig n + c₂ n)
    (hcoeff : ∀ i ∈ modes, eig i - 1 ≠ 0 → coeff₁ i = coeff₂ i) :
    ∀ n, correctedDiff F₁ c₁ n = correctedDiff F₂ c₂ n := by
  intro n
  rw [correctedDiff_finiteModeSignal modes coeff₁ eig hF₁ n]
  rw [correctedDiff_finiteModeSignal modes coeff₂ eig hF₂ n]
  apply finiteModeSignal_eq_of_coeff_eq_on_modes
  intro i hi
  by_cases hgap : eig i - 1 = 0
  · rw [hgap]
    ring
  · rw [hcoeff i hi hgap]

/--
Finite-spectrum observability quotient.

For a pairwise separated spectrum, two carrier-augmented finite-mode
decompositions have the same corrected observable iff their coefficients agree
on every listed non-unit eigenmode.  Thus corrected differencing quotients out
exactly the unit-eigenvalue part of the finite spectral representation.
-/
theorem correctedDiff_eq_iff_coeff_eq_on_nonunit_modes
    {ι : Type*} (modes : Finset ι)
    (coeff₁ coeff₂ eig : ι → K)
    {F₁ c₁ F₂ c₂ : ℕ → K}
    (hF₁ : ∀ n, F₁ n = finiteModeSignal modes coeff₁ eig n + c₁ n)
    (hF₂ : ∀ n, F₂ n = finiteModeSignal modes coeff₂ eig n + c₂ n)
    (hsep : ∀ i ∈ modes, ∀ j ∈ modes, j ≠ i → eig i - eig j ≠ 0) :
    (∀ n, correctedDiff F₁ c₁ n = correctedDiff F₂ c₂ n) ↔
      ∀ i ∈ modes, eig i - 1 ≠ 0 → coeff₁ i = coeff₂ i := by
  constructor
  · intro hcorrected i hi hgap
    exact coefficient_unique_of_same_correctedDiff_decomposition
      (modes := modes) (coeff₁ := coeff₁) (coeff₂ := coeff₂) (eig := eig)
      (target := i) (F₁ := F₁) (c₁ := c₁) (F₂ := F₂) (c₂ := c₂)
      hF₁ hF₂ hcorrected (hsep i hi) hi hgap
  · intro hcoeff
    exact correctedDiff_eq_of_coeff_eq_on_nonunit_modes_of_decompositions
      (modes := modes) (coeff₁ := coeff₁) (coeff₂ := coeff₂) (eig := eig)
      (F₁ := F₁) (c₁ := c₁) (F₂ := F₂) (c₂ := c₂)
      hF₁ hF₂ hcoeff

/--
Full observability for pairwise separated non-unit spectra.

When every listed eigenvalue is non-unit, equality of corrected observables is
equivalent to equality of all listed coefficients.
-/
theorem correctedDiff_eq_iff_coeff_eq_on_modes_of_nonunit
    {ι : Type*} (modes : Finset ι)
    (coeff₁ coeff₂ eig : ι → K)
    {F₁ c₁ F₂ c₂ : ℕ → K}
    (hF₁ : ∀ n, F₁ n = finiteModeSignal modes coeff₁ eig n + c₁ n)
    (hF₂ : ∀ n, F₂ n = finiteModeSignal modes coeff₂ eig n + c₂ n)
    (hsep : ∀ i ∈ modes, ∀ j ∈ modes, j ≠ i → eig i - eig j ≠ 0)
    (hgap : ∀ i ∈ modes, eig i - 1 ≠ 0) :
    (∀ n, correctedDiff F₁ c₁ n = correctedDiff F₂ c₂ n) ↔
      ∀ i ∈ modes, coeff₁ i = coeff₂ i := by
  constructor
  · intro hcorrected i hi
    exact (correctedDiff_eq_iff_coeff_eq_on_nonunit_modes
      (modes := modes) (coeff₁ := coeff₁) (coeff₂ := coeff₂) (eig := eig)
      (F₁ := F₁) (c₁ := c₁) (F₂ := F₂) (c₂ := c₂)
      hF₁ hF₂ hsep).mp hcorrected i hi (hgap i hi)
  · intro hcoeff
    exact (correctedDiff_eq_iff_coeff_eq_on_nonunit_modes
      (modes := modes) (coeff₁ := coeff₁) (coeff₂ := coeff₂) (eig := eig)
      (F₁ := F₁) (c₁ := c₁) (F₂ := F₂) (c₂ := c₂)
      hF₁ hF₂ hsep).mpr (by
        intro i hi _
        exact hcoeff i hi)

/--
If all non-unit coefficients vanish, the finite-mode signal is shift-invariant.

Unit eigenmodes are exactly the pieces killed by adjacent differencing, so a
finite spectral signal supported only on unit modes is invisible to the
corrected observable.
-/
theorem finiteModeSignal_shiftInvariant_of_coeff_eq_zero_on_nonunit_modes
    {ι : Type*} (modes : Finset ι)
    (coeff eig : ι → K)
    (hcoeff : ∀ i ∈ modes, eig i - 1 ≠ 0 → coeff i = 0) :
    ShiftInvariant (finiteModeSignal modes coeff eig) := by
  intro n
  have hdiff :
      correctedDiff (finiteModeSignal modes coeff eig) (fun _ : ℕ => (0 : K)) n = 0 := by
    rw [correctedDiff_finiteModeSignal modes coeff eig
      (F := finiteModeSignal modes coeff eig) (c := fun _ : ℕ => (0 : K))
      (by intro k; simp) n]
    unfold finiteModeSignal
    apply Finset.sum_eq_zero
    intro i hi
    change (coeff i * (eig i - 1)) * eig i ^ n = 0
    by_cases hgap : eig i - 1 = 0
    · rw [hgap]
      ring
    · rw [hcoeff i hi hgap]
      simp
  have hdiff' :
      finiteModeSignal modes coeff eig (n + 1)
        - finiteModeSignal modes coeff eig n = 0 := by
    simpa [correctedDiff] using hdiff
  exact sub_eq_zero.mp hdiff'

/--
A shift-invariant finite-mode signal has no separated non-unit spectral
coefficient.
-/
theorem coeff_eq_zero_on_nonunit_modes_of_finiteModeSignal_shiftInvariant
    {ι : Type*} (modes : Finset ι)
    (coeff eig : ι → K)
    (hsep : ∀ i ∈ modes, ∀ j ∈ modes, j ≠ i → eig i - eig j ≠ 0)
    (hinv : ShiftInvariant (finiteModeSignal modes coeff eig)) :
    ∀ i ∈ modes, eig i - 1 ≠ 0 → coeff i = 0 := by
  intro i hi hgap
  exact coefficient_eq_zero_of_correctedDiff_eq_zero
    (modes := modes) (coeff := coeff) (eig := eig) (target := i)
    (F := finiteModeSignal modes coeff eig) (c := fun _ : ℕ => (0 : K))
    (by intro n; simp)
    (by
      intro n
      unfold correctedDiff
      change finiteModeSignal modes coeff eig (n + 1)
          - finiteModeSignal modes coeff eig n - (0 - 0) = 0
      rw [hinv n]
      abel)
    (hsep i hi) hi hgap

/--
Finite-mode fixed-point theorem.

For a pairwise separated finite spectrum, a finite-mode signal is invariant
under the unit shift iff all listed non-unit coefficients vanish.  This is the
standalone fixed-point form of the observable-kernel theorem.
-/
theorem finiteModeSignal_shiftInvariant_iff_coeff_eq_zero_on_nonunit_modes
    {ι : Type*} (modes : Finset ι)
    (coeff eig : ι → K)
    (hsep : ∀ i ∈ modes, ∀ j ∈ modes, j ≠ i → eig i - eig j ≠ 0) :
    ShiftInvariant (finiteModeSignal modes coeff eig) ↔
      ∀ i ∈ modes, eig i - 1 ≠ 0 → coeff i = 0 := by
  constructor
  · exact coeff_eq_zero_on_nonunit_modes_of_finiteModeSignal_shiftInvariant
      modes coeff eig hsep
  · exact finiteModeSignal_shiftInvariant_of_coeff_eq_zero_on_nonunit_modes
      modes coeff eig

/--
Normalized observation-level extraction.

When the target mode is not fixed by the unit shift (`eig target ≠ 1`), dividing
by the spectral gap recovers the original un-differenced mode.
-/
theorem normalizedFiniteShiftProject_correctedDiff_eq_mode_of_response
    {ι : Type*} [DecidableEq ι]
    (modes : Finset ι) (support : Finset ℕ)
    (coeff eig : ι → K) (target : ι) (weight : ℕ → K)
    {F c : ℕ → K}
    (hF : ∀ n, F n = finiteModeSignal modes coeff eig n + c n)
    (hresp : ∀ i ∈ modes,
      spectralResponse support weight (eig i) = if i = target then 1 else 0)
    (htarget : target ∈ modes)
    (htarget_gap : eig target - 1 ≠ 0) (n : ℕ) :
    finiteShiftProject support weight (correctedDiff F c) n /
        (eig target - 1) =
      coeff target * eig target ^ n := by
  rw [finiteShiftProject_correctedDiff_eq_mode_of_response
    (modes := modes) (support := support) (coeff := coeff) (eig := eig)
    (target := target) (weight := weight) (F := F) (c := c)
    hF hresp htarget n]
  calc
    coeff target * (eig target - 1) * eig target ^ n / (eig target - 1)
        = (coeff target * eig target ^ n) * (eig target - 1) / (eig target - 1) := by
            ring
    _ = coeff target * eig target ^ n := by
            exact mul_div_cancel_right₀ (coeff target * eig target ^ n) htarget_gap

/--
Observation-level extraction using a Lagrange/Vandermonde spectral response.
-/
theorem finiteShiftProject_correctedDiff_eq_mode_of_lagrange_response
    {ι : Type*} [DecidableEq ι]
    (modes : Finset ι) (support : Finset ℕ)
    (coeff eig : ι → K) (target : ι) (weight : ℕ → K)
    {F c : ℕ → K}
    (hF : ∀ n, F n = finiteModeSignal modes coeff eig n + c n)
    (hweights : ∀ i ∈ modes,
      spectralResponse support weight (eig i) =
        lagrangeResponse modes eig target (eig i))
    (hsep : ∀ j ∈ modes, j ≠ target → eig target - eig j ≠ 0)
    (htarget : target ∈ modes) (n : ℕ) :
    finiteShiftProject support weight (correctedDiff F c) n =
      coeff target * (eig target - 1) * eig target ^ n := by
  apply finiteShiftProject_correctedDiff_eq_mode_of_response
    (modes := modes) (support := support) (coeff := coeff) (eig := eig)
    (target := target) (weight := weight) (F := F) (c := c) hF
  · intro i hi
    rw [hweights i hi]
    exact lagrangeResponse_delta modes eig target i hi hsep
  · exact htarget

/--
Normalized observation-level Lagrange extraction.

This is the full finite-mode carrier result: a carrier-augmented observation
with separated finite eigenmodes admits exact recovery of any non-unit target
mode by carrier cancellation, Lagrange shift projection, and division by the
target spectral gap.
-/
theorem normalizedFiniteShiftProject_correctedDiff_eq_mode_of_lagrange_response
    {ι : Type*} [DecidableEq ι]
    (modes : Finset ι) (support : Finset ℕ)
    (coeff eig : ι → K) (target : ι) (weight : ℕ → K)
    {F c : ℕ → K}
    (hF : ∀ n, F n = finiteModeSignal modes coeff eig n + c n)
    (hweights : ∀ i ∈ modes,
      spectralResponse support weight (eig i) =
        lagrangeResponse modes eig target (eig i))
    (hsep : ∀ j ∈ modes, j ≠ target → eig target - eig j ≠ 0)
    (htarget : target ∈ modes)
    (htarget_gap : eig target - 1 ≠ 0) (n : ℕ) :
    finiteShiftProject support weight (correctedDiff F c) n /
        (eig target - 1) =
      coeff target * eig target ^ n := by
  rw [finiteShiftProject_correctedDiff_eq_mode_of_lagrange_response
    (modes := modes) (support := support) (coeff := coeff) (eig := eig)
    (target := target) (weight := weight) (F := F) (c := c)
    hF hweights hsep htarget n]
  calc
    coeff target * (eig target - 1) * eig target ^ n / (eig target - 1)
        = (coeff target * eig target ^ n) * (eig target - 1) / (eig target - 1) := by
            ring
    _ = coeff target * eig target ^ n := by
            exact mul_div_cancel_right₀ (coeff target * eig target ^ n) htarget_gap

end NModeExtraction

end EML.Identities
