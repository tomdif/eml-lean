/-
  # Paper-style EML witness claims

  This file packages the core results as explicit existential witnesses:
  there is an EML syntax tree whose domain-aware evaluation realizes the
  target operation.

  The older files prove many algebraic identities. These theorems are the
  reviewer-facing shape: syntax first, partial semantics second.
-/
import EML.Partial
import EML.Trees

open Real

/-! ## Constants -/

/-- Paper claim: the constant `e` has a pure EML witness of size `K = 3`. -/
theorem paper_claim_e_partial :
    ∃ t : EmlTree, t.eval? = some (exp 1) ∧ t.leafCount = 3 := by
  refine ⟨eml_tree_e, ?_, ?_⟩
  · simp [eml_tree_e, EmlTree.eval?, eml?, log_one]
  · rfl

/-- Paper claim: the constant `0` has a pure EML witness of size `K = 7`. -/
theorem paper_claim_zero_partial :
    ∃ t : EmlTree, t.eval? = some 0 ∧ t.leafCount = 7 := by
  refine ⟨eml_tree_zero, ?_, ?_⟩
  · simp [eml_tree_zero, EmlTree.eval?, eml?, log_one, log_exp, exp_pos]
  · rfl

/-! ## Unary functions -/

/-- Paper claim: `exp` is realized by a unary EML tree. -/
theorem paper_claim_exp_partial :
    ∃ t : EmlExpr, ∀ x : ℝ, t.eval? x = some (exp x) := by
  refine ⟨eml_expr_exp, ?_⟩
  intro x
  simp [eml_expr_exp, EmlExpr.eval?, eml?, log_one]

/-- Paper claim: `log` is realized by a unary EML tree on its natural domain,
    and is undefined outside that domain. -/
theorem paper_claim_log_partial :
    ∃ t : EmlExpr,
      (∀ x : ℝ, 0 < x → t.eval? x = some (log x)) ∧
      (∀ x : ℝ, ¬ 0 < x → t.eval? x = none) := by
  refine ⟨compile logExpr, ?_, ?_⟩
  · intro x hx
    exact compile_log_correct? hx
  · intro x hx
    exact compile_log_undefined? hx

/-- Paper claim: the identity function has a unary EML witness. -/
theorem paper_claim_identity_partial :
    ∃ t : EmlExpr, ∀ x : ℝ, t.eval? x = some x := by
  refine ⟨compile identityExpr, ?_⟩
  intro x
  exact compile_identity_correct? x

/-! ## Constructive trees from the search table -/

/-- Domain-aware version of the explicit subtraction tree. -/
theorem eml_expr_sub_eval? {x : ℝ} (hx : 0 < x) (y : ℝ) :
    eml_expr_sub.eval? x y = some (x - y) := by
  simp only [eml_expr_sub, EmlExpr₂.eval?]
  simp [eml?, hx, log_one, log_exp, exp_log hx, exp_pos]

/-- Paper claim: subtraction has an explicit binary EML witness. -/
theorem paper_claim_sub_partial :
    ∃ t : EmlExpr₂, ∀ x y : ℝ, 0 < x → t.eval? x y = some (x - y) := by
  refine ⟨eml_expr_sub, ?_⟩
  intro x y hx
  exact eml_expr_sub_eval? hx y

set_option linter.flexible false in
/-- Domain-aware version of the explicit negation tree. -/
theorem eml_expr_neg_eval? {x : ℝ} (hxe : x < exp 1) :
    eml_expr_neg.eval? x = some (-x) := by
  have hex : 0 < exp 1 - x := by linarith
  simp only [eml_expr_neg, EmlExpr.eval?]
  simp [eml?, log_one, log_exp, hex, exp_pos]
  rw [exp_log hex]
  ring

/-- Paper claim: negation has an explicit unary EML witness on the domain
    where the searched tree's intermediate logarithm is defined. -/
theorem paper_claim_neg_partial :
    ∃ t : EmlExpr, ∀ x : ℝ, x < exp 1 → t.eval? x = some (-x) := by
  refine ⟨eml_expr_neg, ?_⟩
  intro x hxe
  exact eml_expr_neg_eval? hxe

set_option linter.flexible false in
/-- Domain-aware version of the explicit reciprocal tree. -/
theorem eml_expr_inv_eval? {x : ℝ} (hx : 0 < x) (hlx : log x < exp 1) :
    eml_expr_inv.eval? x = some x⁻¹ := by
  have helx : 0 < exp 1 - log x := by linarith
  simp only [eml_expr_inv, EmlExpr.eval?]
  simp [eml?, hx, log_one, log_exp, helx, exp_pos]
  rw [exp_log helx]
  rw [show exp 1 - log x - exp 1 = -log x by ring]
  rw [exp_neg, exp_log hx]

/-- Paper claim: reciprocal has an explicit unary EML witness on the domain
    where the searched tree's intermediate logarithm is defined. -/
theorem paper_claim_inv_partial :
    ∃ t : EmlExpr,
      ∀ x : ℝ, 0 < x → log x < exp 1 → t.eval? x = some x⁻¹ := by
  refine ⟨eml_expr_inv, ?_⟩
  intro x hx hlx
  exact eml_expr_inv_eval? hx hlx

set_option linter.flexible false in
/-- Domain-aware version of the explicit multiplication tree. -/
theorem eml_expr_mul_eval? {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hlx : log x < exp 1) :
    eml_expr_mul.eval? x y = some (x * y) := by
  have helx : 0 < exp 1 - log x := by linarith
  have hxy : 0 < x * y := mul_pos hx hy
  simp only [eml_expr_mul, EmlExpr₂.eval?]
  simp [eml?, hx, hy, log_one, log_exp, helx, exp_pos]
  rw [exp_log helx]
  have harg : exp 1 - (exp 1 - log x - log y) = log (x * y) := by
    rw [log_mul hx.ne' hy.ne']
    ring
  rw [harg, exp_log hxy]

/-- Paper claim: multiplication has an explicit binary EML witness on the
    searched tree's natural partial-evaluation domain. -/
theorem paper_claim_mul_partial :
    ∃ t : EmlExpr₂,
      ∀ x y : ℝ, 0 < x → 0 < y → log x < exp 1 → t.eval? x y = some (x * y) := by
  refine ⟨eml_expr_mul, ?_⟩
  intro x y hx hy hlx
  exact eml_expr_mul_eval? hx hy hlx
