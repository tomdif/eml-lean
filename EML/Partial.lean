/-
  # Domain-aware partial semantics for EML

  The original core files use Lean's total `Real.log`. That is convenient for
  algebra, but it is not the paper semantics: real `log` is only meant to be
  evaluated on positive inputs.

  This file adds a parallel `Option` semantics. It does not replace the older
  total semantics; it gives the formalization a stricter target for paper-level
  claims and compiler correctness.
-/
import EML.Compile

open Real

/-! ## Partial EML operator -/

/-- Partial real EML operator. `eml? x y` is undefined when `y ≤ 0`. -/
noncomputable def eml? (x y : ℝ) : Option ℝ :=
  if 0 < y then some (exp x - log y) else none

theorem eml?_eq_some {x y : ℝ} (hy : 0 < y) :
    eml? x y = some (exp x - log y) := by
  simp [eml?, hy]

theorem eml?_eq_none {x y : ℝ} (hy : ¬ 0 < y) :
    eml? x y = none := by
  simp [eml?, hy]

theorem eml?_one_right (x : ℝ) : eml? x 1 = some (exp x) := by
  simp [eml?, log_one]

/-! ## Partial evaluation for EML syntax -/

/-- Domain-aware evaluation of constant EML trees. -/
noncomputable def EmlTree.eval? : EmlTree → Option ℝ
  | .one => some 1
  | .app l r => do
      let a ← l.eval?
      let b ← r.eval?
      eml? a b

/-- Domain-aware evaluation of unary EML expressions. -/
noncomputable def EmlExpr.eval? (x : ℝ) : EmlExpr → Option ℝ
  | .one => some 1
  | .var => some x
  | .app l r => do
      let a ← l.eval? x
      let b ← r.eval? x
      eml? a b

/-- Domain-aware evaluation of binary EML expressions. -/
noncomputable def EmlExpr₂.eval? (x y : ℝ) : EmlExpr₂ → Option ℝ
  | .one => some 1
  | .varX => some x
  | .varY => some y
  | .app l r => do
      let a ← l.eval? x y
      let b ← r.eval? x y
      eml? a b

/-! ## Partial evaluation for the exp/log source language -/

/-- Domain-aware evaluation of exp/log expressions. -/
noncomputable def ExpLogExpr.eval? (x : ℝ) : ExpLogExpr → Option ℝ
  | .one => some 1
  | .var => some x
  | .cExp e => do
      let v ← e.eval? x
      some (exp v)
  | .cLog e => do
      let v ← e.eval? x
      if 0 < v then some (log v) else none

/-! ## Compiler correctness under partial semantics -/

/-- The EML compiler preserves domain-aware real semantics exactly. -/
theorem compile_correct? (e : ExpLogExpr) (x : ℝ) :
    (compile e).eval? x = e.eval? x := by
  induction e with
  | one =>
      rfl
  | var =>
      rfl
  | cExp e ih =>
      simp [compile, EmlExpr.eval?, ExpLogExpr.eval?, ih, eml?, log_one]
  | cLog e ih =>
      simp only [compile, EmlExpr.eval?, ExpLogExpr.eval?]
      rw [ih]
      cases h : ExpLogExpr.eval? x e with
      | none =>
          simp
      | some v =>
          by_cases hv : 0 < v
          · have hpos : 0 < exp (exp 1 - log v) := exp_pos _
            simp [hv, eml?, log_one, log_exp, hpos]
          · simp [hv, eml?]

/-! ## Named compiler corollaries -/

theorem compile_exp_correct? (x : ℝ) :
    (compile expExpr).eval? x = some (exp x) := by
  rw [compile_correct?]
  rfl

theorem compile_log_correct? {x : ℝ} (hx : 0 < x) :
    (compile logExpr).eval? x = some (log x) := by
  rw [compile_correct?]
  change (if 0 < x then some (log x) else none) = some (log x)
  simp [hx]

theorem compile_log_undefined? {x : ℝ} (hx : ¬ 0 < x) :
    (compile logExpr).eval? x = none := by
  rw [compile_correct?]
  change (if 0 < x then some (log x) else none) = none
  simp [hx]

theorem compile_identity_correct? (x : ℝ) :
    (compile identityExpr).eval? x = some x := by
  rw [compile_correct?]
  change (if 0 < exp x then some (log (exp x)) else none) = some x
  simp [exp_pos, log_exp]

theorem compile_exp_log_correct? {x : ℝ} (hx : 0 < x) :
    (compile expLogExpr).eval? x = some x := by
  rw [compile_correct?]
  simp [expLogExpr, ExpLogExpr.eval?, hx, exp_log hx]
