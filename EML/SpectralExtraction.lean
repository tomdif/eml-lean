/-
  # Spectral extraction from normalized F-differences

  This file isolates the finite-geometric content of the dilation
  differences from `EML.FDifference`.
-/
import EML.FDifference
import Mathlib.Algebra.Ring.GeomSum

open Real
open scoped BigOperators

namespace EML.Identities

/-- Algebraic core of normalized F-differences: after cancelling one factor
    of `a`, the quotient is an ordinary finite geometric sum. -/
theorem pow_sub_linear_quotient_eq_geom_sum {a : ℝ} (ha0 : a ≠ 0) (ha1 : a ≠ 1)
    (n : ℕ) :
    (a ^ (n + 2) - a) / (a ^ 2 - a) =
      ∑ i ∈ Finset.range (n + 1), a ^ i := by
  have ha_sub : a - 1 ≠ 0 := sub_ne_zero.mpr ha1
  have hden : a ^ 2 - a ≠ 0 := by
    rw [show a ^ 2 - a = a * (a - 1) by ring]
    exact mul_ne_zero ha0 ha_sub
  have hgeom : (∑ i ∈ Finset.range (n + 1), a ^ i) * (a - 1) =
      a ^ (n + 1) - 1 := geom_sum_mul a (n + 1)
  have hnum : a ^ (n + 2) - a = a * (a ^ (n + 1) - 1) := by
    rw [show n + 2 = n + 1 + 1 by omega, pow_succ]
    ring
  calc
    (a ^ (n + 2) - a) / (a ^ 2 - a)
        = (a * (a ^ (n + 1) - 1)) / (a * (a - 1)) := by
            rw [hnum, show a ^ 2 - a = a * (a - 1) by ring]
    _ = (a ^ (n + 1) - 1) / (a - 1) := by
            field_simp [ha0]
    _ = ∑ i ∈ Finset.range (n + 1), a ^ i := by
            rw [eq_comm, eq_div_iff ha_sub]
            exact hgeom

/-- Normalized F-differences are finite geometric sums in the spectral
    parameter `exp x`.

    `D(n+2,x) / D(2,x) = 1 + exp x + ... + exp(n*x)`. -/
theorem normalized_FDiff_nat_eq_geom_sum (n : ℕ) {x : ℝ} (hx : x ≠ 0) :
    FDiff (((n + 2 : ℕ) : ℝ)) x / FDiff 2 x =
      ∑ i ∈ Finset.range (n + 1), exp (((i : ℕ) : ℝ) * x) := by
  have hnpos : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by
    exact_mod_cast Nat.succ_pos (n + 1)
  have h2pos : (0 : ℝ) < 2 := by norm_num
  rw [FDiff_eq_exp_sub hx hnpos, FDiff_eq_exp_sub hx h2pos]
  have h2exp : exp ((2 : ℝ) * x) = exp x ^ (2 : ℕ) := by
    simpa using Real.exp_nat_mul x 2
  rw [h2exp]
  simp_rw [Real.exp_nat_mul]
  exact pow_sub_linear_quotient_eq_geom_sum (exp_ne_zero x)
    (fun h => hx (Real.exp_injective (h.trans Real.exp_zero.symm))) n

/-- Same normalized F-difference formula, indexed directly by a natural
    dilation `k ≥ 2`. -/
theorem normalized_FDiff_eq_geom_sum_of_two_le {k : ℕ} (hk : 2 ≤ k) {x : ℝ}
    (hx : x ≠ 0) :
    FDiff (k : ℝ) x / FDiff 2 x =
      ∑ i ∈ Finset.range (k - 1), exp (((i : ℕ) : ℝ) * x) := by
  have hk_decomp : k - 2 + 2 = k := by omega
  have hrange : k - 2 + 1 = k - 1 := by omega
  simpa [hk_decomp, hrange] using normalized_FDiff_nat_eq_geom_sum (k - 2) hx

/-- The first nontrivial normalized quotient extracts `1 + exp x`. -/
theorem normalized_FDiff_three_eq_one_add_exp {x : ℝ} (hx : x ≠ 0) :
    FDiff 3 x / FDiff 2 x = 1 + exp x := by
  have h := normalized_FDiff_nat_eq_geom_sum 1 hx
  norm_num at h
  simpa [Finset.sum_range_succ, add_comm] using h

/-- Successive normalized F-differences isolate a single exponential mode. -/
theorem normalized_FDiff_succ_sub (n : ℕ) {x : ℝ} (hx : x ≠ 0) :
    FDiff (((n + 3 : ℕ) : ℝ)) x / FDiff 2 x
      - FDiff (((n + 2 : ℕ) : ℝ)) x / FDiff 2 x =
        exp (((n + 1 : ℕ) : ℝ) * x) := by
  exact (exp_nat_mul_eq_FDiff_ladder n hx).symm

end EML.Identities
