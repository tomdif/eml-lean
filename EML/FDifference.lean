/-
  # F-differences and derivative extraction

  This file makes the finite-difference calculus around

      F(x) = exp x + log x

  explicit.  The basic dilation difference

      D(k, x) := F(kx) - F(x) - log k

  removes the logarithmic cocycle and leaves a pure exponential difference.
  Quotients of these differences then extract a ladder of exponentials.
-/
import EML.IdentitiesFamily
import EML.MellinHaar

open Real

namespace EML.Identities

/-! ## Dilation differences -/

/-- The cocycle-cancelled F-difference at dilation factor `k`. -/
noncomputable def FDiff (k x : ℝ) : ℝ := F (k * x) - F x - log k

/-- `FDiff` is exactly the exponential dilation difference on its natural
    positive-dilation domain. -/
theorem FDiff_eq_exp_sub {x k : ℝ} (hx : x ≠ 0) (hk : 0 < k) :
    FDiff k x = exp (k * x) - exp x := by
  exact F_dilate_sub hx hk

/-- The denominator `D(2,x)` is nonzero away from `x = 0`. -/
theorem FDiff_two_ne_zero {x : ℝ} (hx : x ≠ 0) :
    FDiff 2 x ≠ 0 := by
  rw [FDiff_eq_exp_sub hx (by norm_num : (0 : ℝ) < 2)]
  rw [show (2 : ℝ) * x = x + x by ring, exp_add]
  have h_exp_ne_one : exp x ≠ 1 := fun h =>
    hx (Real.exp_injective (h.trans Real.exp_zero.symm))
  have h_sub_ne : exp x - 1 ≠ 0 := sub_ne_zero.mpr h_exp_ne_one
  have hfac : exp x * exp x - exp x = exp x * (exp x - 1) := by ring
  rw [hfac]
  exact mul_ne_zero (exp_pos x).ne' h_sub_ne

/-- **Exponential ladder from F-differences.**

    Consecutive normalized F-differences extract the next exponential:

      exp((n+1)x) = D(n+3,x)/D(2,x) - D(n+2,x)/D(2,x).

    This is the difference form of the geometric-sum identity
    `(a^(n+3)-a)/(a^2-a) - (a^(n+2)-a)/(a^2-a) = a^(n+1)`,
    with `a = exp x`. -/
theorem exp_nat_mul_eq_FDiff_ladder (n : ℕ) {x : ℝ} (hx : x ≠ 0) :
    exp (((n + 1 : ℕ) : ℝ) * x) =
      FDiff (((n + 3 : ℕ) : ℝ)) x / FDiff 2 x
        - FDiff (((n + 2 : ℕ) : ℝ)) x / FDiff 2 x := by
  have h2pos : (0 : ℝ) < 2 := by norm_num
  have hn2pos : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos (n + 1)
  have hn3pos : (0 : ℝ) < ((n + 3 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos (n + 2)
  rw [FDiff_eq_exp_sub hx hn3pos, FDiff_eq_exp_sub hx hn2pos,
      FDiff_eq_exp_sub hx h2pos]
  have e2 : exp ((2 : ℝ) * x) = exp x * exp x := by
    rw [show (2 : ℝ) * x = x + x by ring, exp_add]
  have en2 :
      exp (((n + 2 : ℕ) : ℝ) * x)
        = exp (((n + 1 : ℕ) : ℝ) * x) * exp x := by
    rw [show (((n + 2 : ℕ) : ℝ) * x)
        = (((n + 1 : ℕ) : ℝ) * x) + x by
        norm_num; ring, exp_add]
  have en3 :
      exp (((n + 3 : ℕ) : ℝ) * x)
        = exp (((n + 1 : ℕ) : ℝ) * x) * (exp x * exp x) := by
    rw [show (((n + 3 : ℕ) : ℝ) * x)
        = (((n + 1 : ℕ) : ℝ) * x) + (2 : ℝ) * x by
        norm_num; ring, exp_add, e2]
  rw [e2, en2, en3]
  have h_exp_ne_one : exp x ≠ 1 := fun h =>
    hx (Real.exp_injective (h.trans Real.exp_zero.symm))
  have hsub_ne : exp x - 1 ≠ 0 := sub_ne_zero.mpr h_exp_ne_one
  have hsub_ne' : -1 + exp x ≠ 0 := by
    have : -1 + exp x = exp x - 1 := by ring
    rw [this]
    exact hsub_ne
  have hden : exp x * exp x - exp x ≠ 0 := by
    have hfac : exp x * exp x - exp x = exp x * (exp x - 1) := by ring
    rw [hfac]
    exact mul_ne_zero (exp_pos x).ne' hsub_ne
  field_simp [hden, hsub_ne, hsub_ne']
  ring

/-! ## Derivative extraction -/

/-- If differentiation is available, `F` recovers `exp` immediately. -/
theorem exp_from_F_deriv {x : ℝ} (hx : x ≠ 0) :
    exp x = deriv F x - x⁻¹ := by
  rw [MellinHaar.deriv_F hx]
  ring

/-- If differentiation is available, `F` also recovers `log`. -/
theorem log_from_F_deriv {x : ℝ} (hx : x ≠ 0) :
    log x = F x - deriv F x + x⁻¹ := by
  rw [MellinHaar.deriv_F hx]
  simp [F]

end EML.Identities
