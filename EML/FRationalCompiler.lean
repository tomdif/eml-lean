/-
  # Partial F-rational compiler

  `FRational.lean` proves that the unary function `F = exp + log`, plus
  rational arithmetic, recovers `exp` away from the singular point of the
  quotient formula.  This file adds substitution, a `log` formula, and a
  small compiler from exp/log expressions into F-rational expressions.

  The compiler is deliberately partial: the F-formula for `exp u` uses
  `F(u)`, `F(2u)`, and `F(3u)`, so it requires `u > 0` in the natural real
  semantics of `F`.
-/
import EML.FRational
import EML.Partial

open Real

namespace EML.Identities.FRational

/-! ## Partial F-rational semantics -/

/-- Domain-aware unary `F`: undefined outside the positive real axis. -/
noncomputable def F? (x : ℝ) : Option ℝ :=
  if 0 < x then some (EML.Identities.F x) else none

/-- Domain-aware evaluation for F-rational expressions. Division by zero and
    `F` outside its natural positive domain both return `none`. -/
noncomputable def FExpr.eval? : FExpr → ℝ → Option ℝ
  | .var, x => some x
  | .const c, _ => some c
  | .F e, x => do
      let v ← e.eval? x
      F? v
  | .add e₁ e₂, x => do
      let a ← e₁.eval? x
      let b ← e₂.eval? x
      some (a + b)
  | .sub e₁ e₂, x => do
      let a ← e₁.eval? x
      let b ← e₂.eval? x
      some (a - b)
  | .mul e₁ e₂, x => do
      let a ← e₁.eval? x
      let b ← e₂.eval? x
      some (a * b)
  | .div e₁ e₂, x => do
      let a ← e₁.eval? x
      let b ← e₂.eval? x
      if b = 0 then none else some (a / b)

/-! ## Substitution -/

/-- Substitute `replacement` for every variable occurrence in `body`. -/
def FExpr.subst (body replacement : FExpr) : FExpr :=
  match body with
  | .var => replacement
  | .const c => .const c
  | .F e => .F (e.subst replacement)
  | .add e₁ e₂ => .add (e₁.subst replacement) (e₂.subst replacement)
  | .sub e₁ e₂ => .sub (e₁.subst replacement) (e₂.subst replacement)
  | .mul e₁ e₂ => .mul (e₁.subst replacement) (e₂.subst replacement)
  | .div e₁ e₂ => .div (e₁.subst replacement) (e₂.subst replacement)

/-- Total evaluator commutes with substitution. -/
theorem FExpr.eval_subst (body replacement : FExpr) (x : ℝ) :
    (body.subst replacement).eval x = body.eval (replacement.eval x) := by
  induction body with
  | var => rfl
  | const c => rfl
  | F e ih => simp [FExpr.subst, FExpr.eval, ih]
  | add e₁ e₂ ih₁ ih₂ => simp [FExpr.subst, FExpr.eval, ih₁, ih₂]
  | sub e₁ e₂ ih₁ ih₂ => simp [FExpr.subst, FExpr.eval, ih₁, ih₂]
  | mul e₁ e₂ ih₁ ih₂ => simp [FExpr.subst, FExpr.eval, ih₁, ih₂]
  | div e₁ e₂ ih₁ ih₂ => simp [FExpr.subst, FExpr.eval, ih₁, ih₂]

/-- Partial evaluator commutes with substitution when the replacement
    expression is defined. -/
theorem FExpr.eval?_subst (body replacement : FExpr) {x y : ℝ}
    (h : replacement.eval? x = some y) :
    (body.subst replacement).eval? x = body.eval? y := by
  induction body with
  | var =>
      simp [FExpr.subst, FExpr.eval?, h]
  | const c =>
      simp [FExpr.subst, FExpr.eval?]
  | F e ih =>
      simp [FExpr.subst, FExpr.eval?, ih]
  | add e₁ e₂ ih₁ ih₂ =>
      simp [FExpr.subst, FExpr.eval?, ih₁, ih₂]
  | sub e₁ e₂ ih₁ ih₂ =>
      simp [FExpr.subst, FExpr.eval?, ih₁, ih₂]
  | mul e₁ e₂ ih₁ ih₂ =>
      simp [FExpr.subst, FExpr.eval?, ih₁, ih₂]
  | div e₁ e₂ ih₁ ih₂ =>
      simp [FExpr.subst, FExpr.eval?, ih₁, ih₂]

/-! ## Partial evaluation of the F formulas -/

set_option linter.flexible false in
/-- The K=21 F-rational exp tree is valid in the positive real domain. -/
theorem fFormulaTree_eval? {x : ℝ} (hx : 0 < x) :
    fFormulaTree.eval? x = some (exp x) := by
  have hx_ne : x ≠ 0 := hx.ne'
  have hx2 : 0 < 2 * x := mul_pos (by norm_num) hx
  have hx3 : 0 < 3 * x := mul_pos (by norm_num) hx
  have hden : F (2 * x) - F x - log 2 ≠ 0 := by
    rw [F_dilate_sub hx_ne (by norm_num : (0 : ℝ) < 2)]
    rw [show (2 : ℝ) * x = x + x by ring, exp_add]
    have h_exp_ne_one : exp x ≠ 1 := fun h =>
      hx_ne (Real.exp_injective (h.trans Real.exp_zero.symm))
    have hfac : exp x * exp x - exp x = exp x * (exp x - 1) := by ring
    rw [hfac]
    exact mul_ne_zero (exp_pos x).ne' (sub_ne_zero.mpr h_exp_ne_one)
  unfold fFormulaTree numerator denominator F_threeX F_twoX F_x threeX twoX
  simp [FExpr.eval?, F?, hx, hx2, hx3, hden]
  exact (exp_eq_F_quotient hx_ne).symm

/-- `log x = F(x) - exp x`, using the K=21 exp tree. -/
noncomputable def logFormulaTree : FExpr :=
  .sub F_x fFormulaTree

/-- The F-rational log tree is valid on the positive real domain. -/
theorem logFormulaTree_eval? {x : ℝ} (hx : 0 < x) :
    logFormulaTree.eval? x = some (log x) := by
  unfold logFormulaTree F_x
  simp only [FExpr.eval?]
  rw [fFormulaTree_eval? hx]
  simp [F?, hx, F]

/-! ## Compiler from exp/log expressions to F-rational expressions -/

/-- Compile an exp/log expression into the F-rational grammar. -/
noncomputable def compileToF : ExpLogExpr → FExpr
  | .one => .const 1
  | .var => .var
  | .cExp e => fFormulaTree.subst (compileToF e)
  | .cLog e => logFormulaTree.subst (compileToF e)

/-- The stricter positivity trace needed by the F-rational compiler.
    Every argument fed to the F-based `exp` or `log` formula must be positive. -/
def PositiveTrace (x : ℝ) : ExpLogExpr → Prop
  | .one => True
  | .var => 0 < x
  | .cExp e => PositiveTrace x e ∧ 0 < e.eval x
  | .cLog e => PositiveTrace x e ∧ 0 < e.eval x

/-- Under `PositiveTrace`, the source partial evaluator agrees with the
    existing total evaluator. -/
theorem ExpLogExpr.eval?_eq_eval_of_positiveTrace (e : ExpLogExpr) {x : ℝ}
    (h : PositiveTrace x e) :
    e.eval? x = some (e.eval x) := by
  induction e generalizing x with
  | one => rfl
  | var => rfl
  | cExp e ih =>
      simp [ExpLogExpr.eval?, ExpLogExpr.eval, ih h.1]
  | cLog e ih =>
      simp [ExpLogExpr.eval?, ExpLogExpr.eval, ih h.1, h.2]

/-- Correctness of the partial F-rational compiler on its positive trace
    domain. -/
theorem compileToF_correct? (e : ExpLogExpr) {x : ℝ}
    (h : PositiveTrace x e) :
    (compileToF e).eval? x = some (e.eval x) := by
  induction e generalizing x with
  | one =>
      rfl
  | var =>
      rfl
  | cExp e ih =>
      rw [compileToF]
      rw [FExpr.eval?_subst fFormulaTree (compileToF e) (ih h.1)]
      exact fFormulaTree_eval? h.2
  | cLog e ih =>
      rw [compileToF]
      rw [FExpr.eval?_subst logFormulaTree (compileToF e) (ih h.1)]
      exact logFormulaTree_eval? h.2

/-- The F-rational compiler agrees with source partial semantics on the same
    positive trace domain. -/
theorem compileToF_matches_source? (e : ExpLogExpr) {x : ℝ}
    (h : PositiveTrace x e) :
    (compileToF e).eval? x = e.eval? x := by
  rw [compileToF_correct? e h, ExpLogExpr.eval?_eq_eval_of_positiveTrace e h]

end EML.Identities.FRational
