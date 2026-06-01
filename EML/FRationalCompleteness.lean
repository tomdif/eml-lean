/-
  # Packaged F-rational completeness

  `FRationalCompiler.lean` proves the core induction theorem for compiling
  positive-trace exp/log expressions into the unary F-rational grammar.  This
  file adds a small public-facing layer: existential completeness statements
  and concrete compiled witnesses for the standard expressions.
-/
import EML.FRationalCompiler

open Real

namespace EML.Identities.FRational

/-! ## Completeness packaging -/

/-- Every positive-trace exp/log expression has an F-rational representative
    produced by `compileToF`. -/
theorem compileToF_positiveTrace_complete (e : ExpLogExpr) :
    ∃ f : FExpr,
      f = compileToF e ∧
        ∀ {x : ℝ}, PositiveTrace x e → f.eval? x = some (e.eval x) := by
  refine ⟨compileToF e, rfl, ?_⟩
  intro x hx
  exact compileToF_correct? e hx

/-- On the same positive-trace domain, the compiled F-rational representative
    agrees with the source partial semantics. -/
theorem compileToF_positiveTrace_matches_source (e : ExpLogExpr) :
    ∃ f : FExpr,
      f = compileToF e ∧
        ∀ {x : ℝ}, PositiveTrace x e → f.eval? x = e.eval? x := by
  refine ⟨compileToF e, rfl, ?_⟩
  intro x hx
  exact compileToF_matches_source? e hx

/-! ## Concrete compiled witnesses -/

/-- The direct identity source expression. -/
def varSource : ExpLogExpr := .var

/-- The source expression `log(exp x)`. -/
def logExpSource : ExpLogExpr := .cLog (.cExp .var)

/-- The F-rational witness for `exp x`, produced by `compileToF`. -/
noncomputable def expWitness : FExpr := compileToF expExpr

/-- The F-rational witness for `log x`, produced by `compileToF`. -/
noncomputable def logWitness : FExpr := compileToF logExpr

/-- The F-rational witness for the direct identity expression `x`. -/
noncomputable def identityWitness : FExpr := compileToF varSource

/-- The F-rational witness for `exp(log x)`, produced by `compileToF`. -/
noncomputable def expLogWitness : FExpr := compileToF expLogExpr

/-- The F-rational witness for `log(exp x)`, produced by `compileToF`. -/
noncomputable def logExpWitness : FExpr := compileToF logExpSource

theorem positiveTrace_expExpr_of_pos {x : ℝ} (hx : 0 < x) :
    PositiveTrace x expExpr := by
  simp [PositiveTrace, expExpr, ExpLogExpr.eval, hx]

theorem positiveTrace_logExpr_of_pos {x : ℝ} (hx : 0 < x) :
    PositiveTrace x logExpr := by
  simp [PositiveTrace, logExpr, ExpLogExpr.eval, hx]

theorem positiveTrace_expLogExpr_of_one_lt {x : ℝ} (hx : 1 < x) :
    PositiveTrace x expLogExpr := by
  have hx0 : 0 < x := lt_trans zero_lt_one hx
  have hlog : 0 < log x := Real.log_pos hx
  simp [PositiveTrace, expLogExpr, ExpLogExpr.eval, hx0, hlog]

theorem positiveTrace_logExpSource_of_pos {x : ℝ} (hx : 0 < x) :
    PositiveTrace x logExpSource := by
  have hexp : 0 < exp x := exp_pos x
  simp [PositiveTrace, logExpSource, ExpLogExpr.eval, hx, hexp]

/-- The compiled F-rational witness for `exp x` is correct on the compiler's
    positive-trace domain. -/
theorem expWitness_eval? {x : ℝ} (hx : 0 < x) :
    expWitness.eval? x = some (exp x) := by
  unfold expWitness
  simpa [expExpr, ExpLogExpr.eval] using
    compileToF_correct? expExpr (positiveTrace_expExpr_of_pos hx)

/-- The compiled F-rational witness for `log x` is correct for positive input. -/
theorem logWitness_eval? {x : ℝ} (hx : 0 < x) :
    logWitness.eval? x = some (log x) := by
  unfold logWitness
  simpa [logExpr, ExpLogExpr.eval] using
    compileToF_correct? logExpr (positiveTrace_logExpr_of_pos hx)

/-- The direct identity witness evaluates to the input everywhere. -/
theorem identityWitness_eval? (x : ℝ) :
    identityWitness.eval? x = some x := by
  rfl

/-- The compiled F-rational witness for `exp(log x)` is correct where the
    current F-rational compiler can feed a positive argument to its exp formula. -/
theorem expLogWitness_eval? {x : ℝ} (hx : 1 < x) :
    expLogWitness.eval? x = some x := by
  have hx0 : 0 < x := lt_trans zero_lt_one hx
  unfold expLogWitness
  simpa [expLogExpr, ExpLogExpr.eval, exp_log hx0] using
    compileToF_correct? expLogExpr (positiveTrace_expLogExpr_of_one_lt hx)

/-- The compiled F-rational witness for `log(exp x)` is correct on the
    positive-trace domain imposed by the inner compiled `exp`. -/
theorem logExpWitness_eval? {x : ℝ} (hx : 0 < x) :
    logExpWitness.eval? x = some x := by
  unfold logExpWitness
  simpa [logExpSource, ExpLogExpr.eval] using
    compileToF_correct? logExpSource (positiveTrace_logExpSource_of_pos hx)

end EML.Identities.FRational
