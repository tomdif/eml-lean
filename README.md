# EML: Lean 4 Formalization

A Lean 4 + Mathlib formalization of the results in:

> **Andrzej Odrzywołek** (Institute of Theoretical Physics, Jagiellonian University),
> *"All elementary functions from a single binary operator"*,
> [arXiv:2603.21852](https://arxiv.org/abs/2603.21852) [cs.SC], April 2026.

**All mathematical results from the paper are due to Odrzywołek.** This project is a machine-checked formalization of his work in the Lean 4 theorem prover, plus some original extensions (algebraic structure, calculus, and fixed-point analysis of the EML operator). The discovery of the EML operator, the exhaustive search methodology, the completeness proof strategy, and all identities originate from the paper above.

## The result

Odrzywołek discovered that a single binary operator

```
eml(x, y) = exp(x) - ln(y)
```

together with the constant **1**, generates the entire standard repertoire of a scientific calculator: arithmetic, exponentiation, logarithms, trigonometric and hyperbolic functions, their inverses, and fundamental constants like *e*, *π*, and *i*. This is the continuous analogue of the NAND gate in digital logic.

## What is formalized

**48 EML Lean files. 0 `sorry`s. The prime Hecke coset/slash theorem is proved; the remaining Eichler-analytic gap is exposed as an explicit interface hypothesis in `HeckeAction.lean`, not a proof placeholder.**

> **2026-05-12 correction**: the originally stated `heckeOp_slash_commute` was false for arbitrary `f` (numerical counter-example: `p=2, k=0, γ=T, f(z)=z², τ=3` gives LHS=297/8 vs RHS=257/8). The corrected prime-level statement adds a modularity hypothesis and is now proved from the formal Diamond-Shurman coset decomposition, the real `GL₂(ℝ)⁺` lift, and the slash-sum/coefficient identification. See `EML/HeckeAction.lean` "Important correction" block for details.

### 🆕 Recent additions (NEW)

The 22 files marked **NEW** below are recent work, all on a single research arc: starting from the anti-diagonal identity `e^x = (F(3x) − F(x) − ln 3) / (F(2x) − F(x) − ln 2) − 1` with `F = exp + log`, building outward through universal cocycle mechanism, modular cocycles, an F-rational grammar, Eichler integrals, Hecke operators, tensor-log generators, and finite-mode spectral projection. The arc bridges elementary function theory and analytic number theory, with all proofs machine-checked.

Companion empirical work (in `/Users/thomasdifiore/`):
- `eml_sr_experiment.py` — brute-force comparison of EML grammar vs. standard symbolic-regression grammar.
- `f_tree_search.py` — confirms `exp(x)` is recoverable from `F` in the F-rational grammar at tree-size K = 21; no smaller tree found by enumerating 3.2M candidates up to size 9.
- `f_activation_experiment.py` — PyTorch comparison of F as a neural-network activation vs. ReLU/GELU/Tanh.

Local demo:
- `demos/cocycle_extraction_demo.py` — deterministic synthetic experiment for
  cocycle-corrected spectral extraction. Run with
  `python3 demos/cocycle_extraction_demo.py`.
- `demos/learned_cocycle_extraction_demo.py` — learns the shared eigenvalue
  and cocycle from noisy training orbits, then tests target extraction on
  held-out orbits. Run with
  `python3 demos/learned_cocycle_extraction_demo.py`.
- `demos/multimode_cocycle_stress_demo.py` — harder stress test with two
  spectral modes and a quadratic carrier cocycle; learns the global law from
  noisy orbits and separates both modes on held-out data. Run with
  `python3 demos/multimode_cocycle_stress_demo.py`.
- `demos/unlabeled_orbit_breaker_demo.py` — breaker test that removes training
  orbit labels, adds missing observations and outliers, reconstructs tracks,
  then fits the same spectral/cocycle law. Run with
  `python3 demos/unlabeled_orbit_breaker_demo.py`.
- `demos/joint_orbit_em_demo.py` — EM-style follow-up that alternates between
  fitting the shared spectral/cocycle law and reassigning unlabeled
  observations to orbit hypotheses. Run with
  `python3 demos/joint_orbit_em_demo.py`.
- `demos/soft_orbit_jpda_demo.py` — soft-assignment/JPDA-style variant that
  keeps fractional orbit responsibilities and fits the spectral/cocycle law by
  weighted least squares. Run with
  `python3 demos/soft_orbit_jpda_demo.py`.
- `demos/identifiability_phase_diagram.py` — phase-diagram sweep for weak
  decaying-mode identifiability; compares label-known, greedy unlabeled, and
  weak-prior fits across missingness, outliers, horizon length, spectral gap,
  and decay amplitude. Run with
  `python3 demos/identifiability_phase_diagram.py`.
- `demos/nmode_world_model_demo.py` — AI/world-model style n-mode test:
  learns global latent eigenvalues and a shared carrier, then applies the
  finite Lagrange shift projector from `NModeExtraction.lean`; includes close
  spectral-gap and carrier-mismatch breaker regimes. Run with
  `python3 demos/nmode_world_model_demo.py`.

### Core identities (`Basic.lean`)
- `exp(x) = eml(x, 1)`
- `e = eml(1, 1)`
- `ln(z) = eml(1, eml(eml(1, z), 1))` for z > 0 — paper equation (5)
- `0 = eml(1, eml(eml(1, 1), 1))` — pure EML tree, K = 7
- `-1` and `2` derivable via the exp-log chain

### All 36 calculator primitives (`Arithmetic.lean`, `Transcendental.lean`, `Complex.lean`)

Every primitive from the paper's Table 1 is shown to reduce to `{1, eml}`:

| Category | Primitives |
|---|---|
| **Constants** | 1, e, 0, -1, 2, π, i |
| **Functions** | exp, ln, inv, half, minus, √, sqr, σ, sin, cos, tan, arcsin, arccos, arctan, sinh, cosh, tanh, arsinh, arcosh, artanh |
| **Operations** | +, −, ×, /, x^y, log_b, avg, hypot |

Trigonometric functions and the constants π and i are proved over ℂ using Euler's formula and a complex EML operator `ceml(x,y) = exp(x) - log(y)`.

### Constructive EML trees (`Trees.lean`)

Pure EML trees for the "hard" functions, found by exhaustive brute-force search (reproducing the paper's Table 4 methodology) and verified symbolically in Lean:

| Function | K | Theorem |
|---|---|---|
| `x - y` | 11 | `eml_expr_sub_eval` |
| `-x` | 17 | `eml_expr_neg_eval` |
| `1/x` | 17 | `eml_expr_inv_eval` |
| `x * y` | 17 | `eml_expr_mul_eval` |

The search script (`search.py`) is included for reproducibility.

### EML grammar and expression trees (`Grammar.lean`)
- Inductive types `EmlTree`, `EmlExpr`, `EmlExpr₂` formalizing the context-free grammar `S → 1 | x | eml(S, S)`
- Verified tree evaluations matching Figure 2: exp (K=3), ln (K=7), identity (K=9), zero (K=7), e (K=3)

### Compiler correctness (`Compile.lean`, `ComplexCompile.lean`)
- An `ExpLogExpr` type for expressions built from `{1, x, exp, log}`
- A `compile` function converting exp-log expressions to EML trees
- **`compile_correct`** (`Compile.lean`): over ℝ, unconditional. Real-domain
  evaluation uses `Real.log`, which satisfies `log(exp x) = x` for all `x : ℝ`
  (since `exp x > 0`), so no branch hypothesis is needed.
- **`compile_correct?`** (`Partial.lean`): over ℝ with domain-aware `Option`
  semantics. `eml? x y` is undefined when `y ≤ 0`, and source-language
  `log` is undefined outside its natural positive domain. The compiler
  preserves this partial semantics exactly.
- **`compile_correctC`** (`ComplexCompile.lean`): over ℂ, conditioned on a
  branch predicate `BranchOk x e` that asserts every `cLog` node's inner
  exponent stays in the principal strip `(−π, π]`. The unconditional complex
  version is *false*: at `x = −1` for `e = cLog .var`, compile gives `−πi`
  while the actual value is `πi` — the `2πi` branch discrepancy is real and
  intrinsic to the principal-log setup.

### Domain-aware paper claims (`Partial.lean`, `PaperClaims.lean`)
- `EmlTree.eval?`, `EmlExpr.eval?`, and `EmlExpr₂.eval?` evaluate syntax trees
  in the partial real semantics instead of Lean's total `Real.log` semantics.
- `paper_claim_exp_partial`, `paper_claim_log_partial`,
  `paper_claim_identity_partial`, `paper_claim_sub_partial`,
  `paper_claim_neg_partial`, `paper_claim_inv_partial`, and
  `paper_claim_mul_partial` package key operations as explicit existential
  EML witnesses.
- Constant witnesses for `e` and `0` include checked K-counts:
  `paper_claim_e_partial` and `paper_claim_zero_partial`.

### F-difference, spectral projection, and F-rational compiler (`FDifference.lean`, `SpectralExtraction.lean`, `TwoModeExtraction.lean`, `ThreeModeExtraction.lean`, `NModeExtraction.lean`, `TensorLogSpectral.lean`, `HeckeEulerBridge.lean`, `FRationalCompiler.lean`, `FRationalCompleteness.lean`)
- `FDiff(k, x) := F(kx) − F(x) − log(k)` packages the cocycle-cancelled
  dilation difference, with `FDiff_eq_exp_sub`.
- `exp_nat_mul_eq_FDiff_ladder` extracts the exponential ladder
  `exp((n+1)x)` from consecutive normalized F-differences.
- `normalized_FDiff_nat_eq_geom_sum` proves normalized F-differences are
  finite geometric sums in the spectral parameter `exp(x)`.
- `TwoModeExtraction.lean` proves the two-mode projection law: after carrier
  cancellation, two consecutive corrected differences recover two hidden
  eigenmodes when `λ ≠ 1`, `μ ≠ 1`, and `λ ≠ μ`; it also proves the associated
  second-order annihilating recurrence.
- `ThreeModeExtraction.lean` proves the 3x3 analogue: three consecutive
  corrected differences recover three hidden eigenmodes by applying the
  quadratic annihilator of the other two eigenvalues, with the associated
  third-order annihilating recurrence.
- `NModeExtraction.lean` proves the finite n-mode extraction theorem: iterated
  annihilator filters and arbitrary finite shift filters with Kronecker-delta
  spectral response isolate the selected eigenmode; the Lagrange/Vandermonde
  response supplies the general separated-eigenvalue denominator, and the
  normalized observation-level theorem recovers any non-unit target mode from
  a carrier-augmented finite spectral signal after corrected differencing.
  It also proves the constructive separated-mode annihilator: choosing the
  non-target eigenvalues as roots recovers the target mode directly, while
  shift-invariant additions are formal gauge freedoms and unit eigenmodes are
  exactly killed by adjacent corrected differences. Dually, the full-spectrum
  annihilator `∏ᵢ(S − λᵢ)` kills every carrier-corrected finite-mode
  observation, giving the general n-mode recurrence in factored shift-filter
  form. The same machinery proves coefficient identifiability: over a fixed
  separated non-unit spectrum, coefficients depend only on the corrected
  observable, so gauge-equivalent carriers cannot change the target coefficient.
  It also identifies the observable kernel: if the corrected observable is
  identically zero, all separated non-unit coefficients vanish; conversely,
  changing only unit-eigenvalue coefficients leaves the corrected observable
  unchanged. Equivalently, for a pairwise separated spectrum, two decompositions
  have the same corrected observable iff they agree on every listed non-unit
  coefficient; if all modes are non-unit, the corrected observable determines
  all listed coefficients. The fixed-point form is also proved: for a pairwise
  separated finite spectrum, a finite-mode signal is shift-invariant iff all
  non-unit coefficients vanish. The extracted component is also proved to be a
  pure shift eigenmode, i.e. it is killed by `S − λ_target`; summing all
  extracted corrected modes reconstructs the corrected observable, and summing
  normalized extracted modes reconstructs the original finite spectral signal
  when all listed modes are non-unit.
- `TensorLogSpectral.lean` proves the scalar spectral shadow of
  `log(A ⊗ B) = log A ⊗ I + I ⊗ log B`: product/tensor eigenvalues become
  additive log-generator coordinates.
- `HeckeEulerBridge.lean` packages the two-mode recurrence as a local
  Euler/Hecke skeleton with Satake trace `α + β`, determinant `αβ`, Euler
  quadratic factorization, and direct instantiation by cocycle-corrected
  observations.
- `exp_from_F_deriv` and `log_from_F_deriv` show that if differentiation is
  allowed, unary `F` recovers both `exp` and `log` immediately.
- `FExpr.subst`, `logFormulaTree`, and `compileToF` give a partial compiler
  from exp-log expressions into the F-rational grammar on the positive trace
  domain.
- `compileToF_positiveTrace_complete` packages unary F-rational completeness
  for positive-trace exp/log expressions, with concrete compiled witnesses for
  `exp`, `log`, identity, `exp(log x)`, and `log(exp x)`.

### Diagonal basis and cocycle extraction (`DiagonalBasis.lean`, `CocycleCarrier.lean`, `CocycleSheffer.lean`)
- `DiagonalBasis.lean` packages the two EML traces
  `eml(x, x⁻¹) = exp(x) + log(x)` and `eml(x, x) = exp(x) − log(x)` as an
  invertible two-channel transform, recovering `exp` and `log` by averaging.
- `CocycleCarrier` abstracts the common "add a carrier, subtract its cocycle,
  recover the target difference" pattern.
- `CocycleSheffer.spectralExtract_eq_target` proves the general spectral
  extraction theorem: if a target is an eigenfunction for a carrier transform,
  the normalized carrier-corrected difference recovers the target.
- Instances package dilation/log, translation/id, modular `T`, modular `S`,
  Dedekind-eta `T/S`, and Eichler slash-boundary carriers under one interface.
- `ModularBridge.lean` rederives the modular `T/S`, eta `T/S`, and Eichler
  identities uniformly from `CocycleCarrier.cancellation`.
- `HeckeAction.lean` now uses a real `EichlerRealizationPair` boundary
  predicate instead of the previous `True` placeholder for period-cocycle
  realization.

### Exp-log pair (`ExpLog.lean`)
- Paper equation (1): `x × y = exp(ln x + ln y)` and `x + y = ln(exp x · exp y)`
- Subtraction, division, negation, reciprocal, integers via exp-log

### Operator variants (`Variants.lean`)
- EDL operator: `edl(x, y) = exp(x) / ln(y)` — paper equation (4b)
- Negated EML: `neml(x, y) = ln(x) - exp(y)` — paper equation (4c)
- Relationships between variants

### Master formula (`MasterFormula.lean`)
- Level-1 and level-2 parametrized master formulas — paper equation (6)
- Recovering `exp(x)`, `e`, and `exp(exp(x))` from specific parameter choices
- Parameter count formula: `5 × 2ⁿ − 6`

### The suc/pre/inv identity (`SucPreInv.lean`)
- `suc(inv(pre(inv(suc(inv(x)))))) = -x` — paper Section 2

### Algebraic structure (`Algebra.lean`) — *original*
Properties of eml as a binary operation, not discussed in the paper:
- **Non-commutativity**: `eml(0, 1) = 1 ≠ e = eml(1, 0)`
- **Non-associativity**: `eml(eml(0,1), 1) = e ≠ 0 = eml(0, eml(1,1))`
- **No identity element**: no `e` exists such that `eml(e, x) = x` for all `x`, nor `eml(x, e) = x` for all `x`

### Calculus of EML (`Calculus.lean`) — *original*
Differential and monotonicity properties of eml:
- **Partial derivatives**: `∂/∂x eml(x, y) = exp(x)` and `∂/∂y eml(x, y) = -1/y`
- **Monotonicity**: strictly increasing in x, strictly decreasing in y (for y > 0)
- **Injectivity**: injective in each argument (for y > 0 in the second)

### Fixed points and zeros (`FixedPoints.lean`) — *original*
Analysis of special values of eml:
- **Zero set**: `eml(a, b) = 0 ↔ b = exp(exp(a))`
- **Level sets**: `eml(a, b) = c ↔ b = exp(exp(a) - c)` for b > 0
- **Fixed point equation**: `eml(x, x) = x ↔ exp(x) - x = log(x)`
- **Fixed points satisfy x > 1** (proved via strict convexity of exp)
- **Self-application**: `eml(x, eml(x, 1)) = exp(x) - x`

### Anti-diagonal F identities, **NEW**

The "anti-diagonal" of EML is the function `F(x) := eml(x, x⁻¹) = exp(x) + log(x)`. The single combinatorial fact `log(k·x) − log(x) = log(k)` generates a wide family of identities relating `F` at dilated points to algebraic combinations of `exp`.

**Attribution**: the core identity

```
e^x = (F(3x) − F(x) − log 3) / (F(2x) − F(x) − log 2) − 1
```

with `F(x) = exp(x) + log(x)` is **also due to Andrzej Odrzywołek** (the same author whose EML paper this repo formalizes — see [tweet announcement, May 2026]). The identity was the entry point for the work in this section, and is not originated by this project. What follows in the seventeen files below is a machine-checked formalization of Odrzywołek's identity together with extensions and structural observations built on top of it: the universal mechanism (`IdentitiesZoo`), the negative result on iterated logs (`LogLogBreaks`), the differential / multiplicative-Haar reformulation (`MellinHaar`), the translation-group analog (`TranslationCocycle`), the general cocycle-cancellation framework (`CocycleMechanism`), the modular T- and S-cocycles (`ModularCocycle`, `SCocycle`), the von Mangoldt bridge (`VonMangoldt`), the F-rational grammar with the K=21 verification (`FRational`), and the algebraic skeletons for Eichler integrals and Hecke operators (`EichlerIntegral`, `HeckeAction`). Each file's header docstring credits the relevant classical reference where applicable.

#### `Identities.lean` — The main identity *(NEW)*

For `x ≠ 0`,
```
e^x = (F(3x) − F(x) − log 3) / (F(2x) − F(x) − log 2) − 1.
```

- `F_eq_eml_inv`: `F(x) = eml(x, x⁻¹)`, placing F as a specific EML expression.
- `F_dilate_sub`: `F(k·x) − F(x) − log(k) = exp(k·x) − exp(x)` — the cancellation lemma underlying everything else.
- `exp_eq_F_quotient`: the main identity, by reduction to `(a³ − a)/(a² − a) = a + 1` with `a = e^x`.

#### `IdentitiesFamily.lean` — Family extensions *(NEW)*

- `exp_mul_eq_F_quotient`: infinite cyclotomic family, `e^{(m−1)x}` from `F` at `{x, m·x, (2m−1)·x}` for all real `m ≥ 2`.
- `F_pow`, `F_pow_ratio_eq`: power-function anti-diagonal `F_a(x) := x^a + log(x)`. The ratio `(F_a(3x) − F_a(x) − log 3) / (F_a(2x) − F_a(x) − log 2) = (3^a − 1)/(2^a − 1)` is constant in `x` and encodes the exponent `a`.
- `F_second_diff`: second-order finite difference `F(3x) − 2F(2x) + F(x) = e^x(e^x − 1)² + log(3/4)`.
- `sinh_eq_F_diff`, `cosh_eq_F_sum`: hyperbolic functions from the parity reflection `F(x) ± F(−x)`.
- `F_inv_sum`, `F_inv_diff`: inversion identities. `F(x) + F(1/x) = e^x + e^{1/x}` — log is odd under inversion and cancels in the sum.
- `F_dilate_cocycle`: the dilation difference `c(k, x) = F(k·x) − F(x) − log(k)` is a 1-cocycle for the multiplicative-group action on ℝ.

#### `IdentitiesZoo.lean` — Universal mechanism *(NEW)*

- `anti_diag_dilate_sub`: for **any** function `g`, the function `F_g(x) := g(x) + log(x)` satisfies `F_g(k·x) − F_g(x) − log(k) = g(k·x) − g(x)`. The choice of `g` is irrelevant; the cancellation rests purely on `log`.
- Specializations: `F_sin`, `F_cos`, `F_sinh`, `F_cosh`, `F_id` (with `g = identity`).

#### `LogLogBreaks.lean` — Negative result *(NEW)*

Replacing `log(x)` by `log(log(x))` breaks the cancellation. `F_loglog_breaks`: at `x = e`, `k = e`, the residual is `log 2 − 1`, which is negative since `log 2 < log e = 1`. This rules out iterated logs and singles out log at "depth 1" as uniquely positioned.

#### `ComplexIdentities.lean` — Trig from F at imaginary argument *(NEW)*

Define `F_C(z) := exp(z) + log(z)` over ℂ. For `x > 0`:
- `F_C_imag_re`: `Re(F_C(i·x)) = cos(x) + log(x)`.
- `F_C_imag_im`: `Im(F_C(i·x)) = sin(x) + π/2`.
- `cos_eq_F_C_re`, `sin_eq_F_C_im`: trig extraction from `F_C`.

#### `MellinHaar.lean` — Differential structure / Haar bridge *(NEW)*

- `hasDerivAt_F`: `F'(x) = exp(x) + x⁻¹`. The `x⁻¹` summand is the density of the multiplicative Haar measure `dx/x` on `(ℝ⁺, ·)`; the `exp(x)` summand is the F-tangent that survives dilation differences.
- `F_euler_eq`: `x · F'(x) − 1 = x · exp(x)` (Euler-operator form).
- `hasDerivAt_F_deriv`: `F''(x) = exp(x) − 1/x²`.

The differential characterization makes explicit why the `log(k)` constants pervade every identity in this section: they are line integrals of the multiplicative-Haar density `1/x` from `1` to `k`.

#### `MultiVar.lean` — Multi-variable extension *(NEW)*

`F₂(x, y) := exp(x) + exp(y) + log(x) + log(y) = F(x) + F(y)`. Joint and independent dilations give analogous identities with `2·log(k)` and `log(a) + log(b)` respectively.

#### `VonMangoldt.lean` — Number-theoretic structure *(NEW)*

The dilation cocycle `c(k) := log(k)`, restricted to natural-number dilations, decomposes via the von Mangoldt function `Λ`:
- `cocycle_eq_logSum_vonMangoldt`: `c(n) = log(n) = ∑_{d ∣ n} Λ(d)` (the standard `log = Λ ∗ 1` Dirichlet identity).
- `cocycle_at_prime_power`: `c(p^j) = j · log(p)` for prime `p`.
- `F_dilate_sub_prime_power`, `F_dilate_sub_divisor_sum`: F-identities expressed in `Λ` form.

The cocycle of the F-identity is the same `log = Λ ∗ 1` decomposition that drives the explicit formula in analytic number theory. The theorems here are structural — they identify the vocabulary, not the content.

#### `Characterization.lean` — Converse universal mechanism *(NEW)*

The universal mechanism in `IdentitiesZoo` proves `F = g + α·log + const` is *sufficient* for the dilation cancellation. This file proves it is also *necessary*:
- `pure_log_characterization`: if `h(k·x) − h(x) = α·log(k)` for all positive `x, k`, then `h(x) = α·log(x) + h(1)`. A three-line proof via `k := x⁻¹`.
- `dilation_decomposition`: if `F(k·x) − F(x) − α·log(k) = g(k·x) − g(x)` for all positive `x, k`, then `F = g + α·log + (F(1) − g(1))`.
- `F_unique_up_to_constant`: specialization — the canonical `F = exp + log` is uniquely characterized (up to additive constant) by its dilation-cancellation behavior.

Combined with `F_dilate_sub` (existence direction), this gives a complete characterization of F by dilation differences.

#### `FRational.lean` — Univariate Sheffer completeness *(NEW)*

A different completeness result: the *univariate* function `F` plus rational arithmetic suffices to recover `exp` (and hence everything else).
- `FExpr` — inductive grammar: leaves (`var`, `const ℝ`), unary (`F`), binary (`+, −, ×, ÷`).
- `fFormulaTree` — explicit K=21 tree `((F(3x) − F(x) − log 3) / (F(2x) − F(x) − log 2)) − 1` for `exp(x)`.
- `fFormulaTree_size : fFormulaTree.size = 21` and `fFormulaTree_eval : fFormulaTree.eval x = exp x` (for `x ≠ 0`).
- `exp_from_univariate`, `exp_K_in_F_rational_at_most_21`: arity-reduction theorems (binary `eml` at K=3 → univariate `F` at K≤21, a ~7× node cost for arity reduction).

#### `TranslationCocycle.lean` — Translation analog of F *(NEW)*

The dilation F-mechanism is one instance of "cocycle cancellation under a group action." For the translation group `(ℝ, +)`, the canonical 1-cocycle is the identity, giving anti-diagonal `F̃(x) := exp(x) + x`:
- `F_trans_translate_sub`: `F̃(x+a) − F̃(x) − a = exp(x+a) − exp(x)`. Unconditional (no positivity needed).
- `exp_eq_F_trans_quotient`: `exp(a) = (F̃(x+2a) − F̃(x) − 2a) / (F̃(x+a) − F̃(x) − a) − 1` for `a ≠ 0`. Extracts `a` (the shift), not `x`.

#### `CocycleMechanism.lean` — General unifying theorem *(NEW)*

- `cocycle_cancellation`: abstract theorem unifying dilation and translation. For any transformation `T : ℝ → ℝ` and any "carrier" function `c̃` with `c̃(T x) − c̃(x) = c`, the function `g + c̃` satisfies the F-style cancellation against `g`.
- `dilate_specialization`, `translate_specialization`: recover `F_dilate_sub` and `F_trans_translate_sub` from the abstract theorem.

#### `ModularCocycle.lean` — F-mechanism on the upper half plane *(NEW)*

The T-action `τ ↦ τ + 1` on `ℍ` (Mathlib's `ModularGroup.T`) has cocycle value 1.
- `F_mod g τ := g τ + (τ : ℂ)` and `F_mod_T_cocycle`: T-cocycle theorem.
- `F_mod_T_invariant_g`: clean specialization for T-periodic `g` (e.g., weight-0 modular forms).
- `F_mod_T_pow_cocycle`: T^n cocycle iteration.

#### `SCocycle.lean` — S-action with log carrier *(NEW)*

The S-action `τ ↦ −1/τ` on `ℍ` has a τ-dependent cocycle (unlike T's constant cocycle).
- `F_mod_S g τ := g τ + Complex.log τ`.
- `c_S_eq`: closed-form `c_S(τ) = π·I − 2·log(τ)` via `Complex.log_inv` + `arg_neg_eq_arg_sub_pi_of_im_pos`. Verified numerically at τ = i (gives 0) and τ = 2i (gives −2·log 2).
- `F_mod_S_S_cocycle`, `F_mod_S_S_cocycle_explicit`: S-cocycle and explicit form.

#### `EtaCocycle.lean` — T and S cocycles of `log η` *(NEW)*

Classical Dedekind eta transformations (Rademacher), machine-checked.
- `eta_T_smul`: `η(T·τ) = exp(π·I/12) · η(τ)`. Derived from scratch — Mathlib has only the S-transformation (in `Discriminant.lean`) at the time of writing.
- `eta_S_smul`: packaging of Mathlib's S-transformation for SL(2,ℤ).
- `F_mod_eta_T_cocycle`: T-cocycle (constant `π·I/12`).
- `F_mod_eta_S_cocycle`: S-cocycle (carrier `(1/2)·log(-Iτ)`).
- Branch-compatibility hypotheses are honest side conditions matching `Complex.log_mul_eq_add_log_iff`.

#### `EichlerIntegral.lean` — Algebraic skeleton of Eichler integrals *(NEW)*

The natural higher-weight analog of additive cocycles. The cocycle becomes **polynomial-valued** (period polynomial) instead of scalar.
- `EichlerData k` — structure carrying `f, F, periodPoly`, the structural relation `F(γτ) − (cτ+d)^{k−2} · F(τ) = periodPoly γ(τ)`, and a degree bound.
- `slash_mul_sub` — abstract slash 1-cocycle identity.
- `periodFunction_cocycle` and `periodPoly_cocycle_pointwise` — algebraic cocycle property of the period polynomial proved structurally (no integration needed).
- `polynomial_ext_of_eq_on_upperHalfPlane` — polynomials in `ℂ[X]` are determined by their values on `ℍ` (helper lemma, no Eichler structure needed).
- Future interface work: actual integral construction `∫_τ^{i∞} f(z)(z-τ)^{k−2} dz` and polynomial-valued slash action.

#### `HeckeAction.lean` — Hecke operator skeleton *(NEW)*

The bridge from Eichler cocycles to L-functions of cusp forms. Mathlib has **no** Hecke-operator infrastructure (verified by searching all of Mathlib — only "Hecke's bound" on Fourier coefficients is present); this file establishes the framework.
- `heckeOp p hp k f` — definition of `T_p` in weight `k`.
- `heckeOp_add`, `heckeOp_smul`, `heckeOp_zero`: linearity. **Proved.**
- `HeckeCosets.indexedPrimeRep_leftEquivalent_iff_eq` and `existsUnique_indexedPrimeRep_leftEquivalent_of_prime_det`: direct indexed Diamond-Shurman prime coset decomposition. **Proved.**
- `heckeOpSlashIndexed`: conceptual slash-sum formula `Σ_i f ∣[k] g_i` over the `p + 1` Hecke representatives.
- `heckeOpSlashIndexed_eq_heckeOpIndexed`: slash-sum formula equals the coefficient formula defining `T_p`. **Proved.**
- `indexedHeckeSlashCompatibility_all` and `heckeSlashCompatibility_all`: prime Diamond-Shurman slash compatibility in all integer weights. **Proved.**
- `heckeOp_slash_commute_of_modular_prime`: `T_p` commutes with `∣[k] γ` **on slash-invariant `f`** for prime `p`. The general statement without modularity remains false — see the inline "Important correction" block for the explicit counter-example. **Proved.**
- `heckeOp_preserves_slash_invariance_prime`: corollary that prime `T_p` preserves the space of slash-invariant functions. **Proved.**
- `boundaryEichlerCocycle`, `eichlerDataCocycle`, and `eichlerRealizationPair_of_eichlerData`: bridge the algebraic `EichlerData` period-function cocycle into the Hecke/Eichler interface with the standard cocycle orientation `c(γδ)=c(γ)∣δ+c(δ)`. **Proved.**
- `EichlerCocycle` zero/add/neg/sub operations, boundary linearity, and `heckeCochainOp_add/sub`: cohomological algebra for period cocycles. **Proved.**
- `EichlerCohomologous`, `EichlerCohomologousSetoid`, and `EichlerCohomologyClass`: function-valued `H¹` equivalence relation and quotient type; reflexivity, symmetry, transitivity, add/neg/sub compatibility, `AddCommGroup` instances for cocycles and cohomology classes, quotient zero/add/neg/sub operations, class soundness/exactness, scalar representative lemmas, and the boundary characterization `[Ψ]=0 ↔ Ψ` is a boundary. **Proved.**
- `boundaryEichlerHom` and `EichlerCohomologyClass.eq_zero_iff_boundaryHom_image`: package the Eichler boundary as an additive homomorphism and identify the zero cohomology class with the image of that boundary map. **Proved.**
- `IsEichlerPeriodCocycle_iff_class_zero`, `eichlerDataCocycle_class_zero`, and `EichlerRealizationPair.source_class_zero/target_class_zero`: realized function-valued period-boundary cocycles are exactly zero classes in this quotient. This formally marks the next nontrivial direction: refine the coefficient module or use a relative/parabolic quotient to retain Manin/Eichler period information. **Proved.**
- `EichlerBoundaryCondition`, `RelativeEichlerCohomologous`, `RelativeEichlerCohomologyClass`, and `IsAllowedEichlerPeriodCocycle_iff_relative_class_zero`: generic relative/parabolic boundary quotient scaffold. It quotients only by boundaries whose carriers satisfy a chosen additive boundary condition, with an `AddCommGroup` structure, an absolute-specialization theorem, and a forgetful additive hom `RelativeEichlerCohomologyClass.toAbsolute` to the absolute quotient. **Proved.**
- `EichlerBoundaryCondition.zeroOnly`, `relative_zeroOnly_iff_eq`, and `RelativeEichlerCohomologyClass.zeroOnlyAddEquivCocycle`: the finest relative quotient collapses no nonzero boundary and is additively equivalent to the raw group of Eichler cocycles. Together with `EichlerBoundaryCondition.all`, this brackets the whole relative quotient ladder between cocycles and absolute cohomology. **Proved.**
- `EichlerBoundaryCondition.Refines`, `RelativeEichlerCohomologyClass.mapOfRefines`, `mapOfRefines_refl`, and `mapOfRefines_trans`: functorial maps between relative quotients when one boundary condition allows fewer carriers than another. This gives a formal comparison calculus for parabolic/relative quotients. **Proved.**
- `RelativeEichlerCohomologyClass.addEquivOfRefines`: mutual refinement of boundary conditions induces an additive equivalence of the corresponding relative quotients, with proof-irrelevance for the chosen refinement witnesses via `mapOfRefines_congr`. **Proved.**
- `mapOfRefines_of_eq_zero_iff`, `mapOfRefines_zeroOnly_eq_zero_iff`, and `toAbsolute_of_eq_zero_iff_boundary`: kernel/visibility diagnostics for quotient comparison maps. A representative dies under a coarser quotient exactly when it is a boundary allowed by the coarser boundary condition. **Proved.**
- `mapOfRefines_of_eq_iff`, `mapOfRefines_zeroOnly_eq_iff`, and `toAbsolute_of_eq_iff_cohomologous`: equality/identification diagnostics for quotient comparison maps. Two representatives become equal under a coarser quotient exactly when they are relatively cohomologous for the coarser boundary condition. **Proved.**
- `EichlerBoundaryCondition.inf`, `inf_refines_left/right`, `refines_inf`, and `RelativeEichlerCohomologyClass.infToProduct`: meet/intersection of boundary conditions, with an additive map from the common finer quotient into the product of the two coarser relative quotients. This gives a machine-checked way to run two boundary filters or parabolic observers in parallel. **Proved.**
- `RelativeEichlerCohomologyClass.infCommAddEquiv`, `infZeroOnlyAddEquiv`, and `infAllAddEquiv`: meet commutativity and identity laws promoted from refinement maps to actual additive equivalences of relative quotients. **Proved.**
- `RelativeEichlerCohomologyClass.infIdemAddEquiv`: meet idempotence `B ∧ B = B` promoted to an additive equivalence of relative quotients. **Proved.**
- `RelativeEichlerCohomologyClass.infAssocAddEquiv` and `infSupAbsorbAddEquiv`: meet associativity and absorption `B ∧ (B ∨ C) = B` promoted to additive equivalences of relative quotients. **Proved.**
- `RelativeEichlerCohomologyClass.infToProduct_eq_zero_iff` and `infToProduct_of_eq_zero_iff`: a class in the meet quotient dies under the product observer exactly when both projected observer classes vanish. **Proved.**
- `RelativeEichlerCohomologyClass.infToProduct_eq_iff` and `infToProduct_of_eq_iff`: equality under the product observer is exactly simultaneous equality after both projected observers. **Proved.**
- `EichlerBoundaryCondition.sup`, `refines_sup_left/right`, `sup_refines`, `relative_sup_iff_exists_intermediate`, and `RelativeEichlerCohomologyClass.productToSup`: join/sum of boundary conditions, with a quotient-fusion map from two relative quotients into the coarser quotient that kills boundaries allowed by either observer. The relation theorem factors joined equivalence through an intermediate cocycle. **Proved.**
- `RelativeEichlerCohomologyClass.supCommAddEquiv`, `supZeroOnlyAddEquiv`, and `supAllAddEquiv`: join commutativity, identity, and absorption laws promoted to additive equivalences of relative quotients. **Proved.**
- `RelativeEichlerCohomologyClass.supIdemAddEquiv`: join idempotence `B ∨ B = B` promoted to an additive equivalence of relative quotients. **Proved.**
- `RelativeEichlerCohomologyClass.supAssocAddEquiv` and `supInfAbsorbAddEquiv`: join associativity and absorption `B ∨ (B ∧ C) = B` promoted to additive equivalences of relative quotients. **Proved.**
- `RelativeEichlerCohomologyClass.productToSup_of_eq_zero_iff`: fusion-kernel diagnostic; a pair of representatives fuses to zero exactly when their sum is a boundary allowed by the joined boundary condition. **Proved.**
- `RelativeEichlerCohomologyClass.productToSup_of_eq_iff`: equality after quotient fusion is exactly relative cohomology of the summed representatives under the joined boundary condition. **Proved.**
- `RelativeEichlerCohomologyClass.allAddEquivAbsolute`: quotient-level additive equivalence showing the unrestricted relative quotient `EichlerBoundaryCondition.all` is exactly the absolute Eichler cohomology quotient. This upgrades `relative_all_iff_cohomologous` from a relation theorem to a full additive equivalence. **Proved.**
- `EichlerCohomologyInvariant` and `RelativeEichlerCohomologyInvariant`: additive cocycle invariants that kill absolute or allowed relative boundaries factor through the corresponding cohomology quotient. Absolute invariants induce relative invariants, and the relative lift agrees with the absolute lift after `toAbsolute`. This is the abstract hook for future parabolic/period-obstruction maps. **Proved.**
- `RelativeEichlerCohomologyInvariant.restrictOfRefines` and `restrictOfRefines_lift_eq_lift_mapOfRefines`: invariants are functorial under boundary-condition refinement. An invariant for a coarser quotient restricts to any finer quotient, and its lift commutes with the refinement map. **Proved.**
- `RelativeEichlerCohomologyInvariant.restrictOfRefines_refl` and `restrictOfRefines_trans`: invariant restriction is formally functorial; identity refinement is the identity on invariants, and composed refinements compose as expected. **Proved.**
- `RelativeEichlerCohomologyInvariant.restrictOfRefines_lift_eq_lift_addEquivOfRefines` and `addEquivOfRefines_lift_eq`: mutually refined observer quotients preserve lifted invariant values, so equal cocycle-level invariants compute the same quantity after quotient equivalence. **Proved.**
- `RelativeEichlerCohomologyInvariant.toAbsoluteAll` and `toAbsoluteAll_lift_eq_lift_ofAbsoluteAll`: an invariant on the unrestricted relative quotient is exactly an absolute boundary-killing invariant, with lifts compatible under `ofAbsoluteAll` / `allAddEquivAbsolute.symm`. **Proved.**
- `RelativeEichlerCohomologyInvariant.pairOnInf` and `pairOnInf_lift`: two invariants for two different relative quotients combine into a product-valued invariant on the meet quotient, and the lifted invariant is the pair of the two projected lifts. **Proved.**
- `RelativeEichlerCohomologyInvariant.pairOnInf_lift_of` and `pairOnInf_lift_infToProduct`: paired meet invariants have direct representative-level evaluation and factor through the canonical product observer map. **Proved.**
- `RelativeEichlerCohomologyInvariant.pairOnInf_lift_eq_iff` and `pairOnInf_lift_eq_zero_iff`: product-valued meet invariants identify equality and vanishing componentwise after projection to the two observer quotients. **Proved.**
- `RelativeEichlerCohomologyInvariant.ofSupBoundaryZero`, `glueOnSup`, and `glueOnSup_lift_left/right`: a cocycle-level invariant that kills both boundary conditions descends to the joined quotient; two relative invariants with the same cocycle-level map glue across quotient fusion. **Proved.**
- `RelativeEichlerCohomologyInvariant.glueOnSup_lift_productToSup`: a glued join invariant evaluates quotient fusion as the sum of the two component lifted invariant values. **Proved.**
- `RelativeEichlerCohomologyInvariant.glueOnSup_lift_of`, `glueOnSup_lift_of_eq_right`, `glueOnSup_lift_productToSup_of`, `glueOnSup_lift_productToSup_eq_iff`, and `glueOnSup_lift_productToSup_eq_zero_iff`: glued join invariants now have direct representative evaluation plus equality and vanishing tests after quotient fusion. **Proved.**
- `heckeCochainOp_boundary_eq_boundary_heckeOp_of_slash_commute`: if `T_p` commutes with the coefficient slash action on a carrier, then it sends that carrier's Eichler boundary to the boundary of `T_p` applied to the carrier. **Proved.**
- `BoundaryCarrierHeckeSlashCompatible`, `BoundaryClassHeckeSlashCompatible`, `EichlerCohomologous_of_heckeCochainOp_eq_of_boundary_slash_commute`, `EichlerRealizationPair.targets_cohomologous_of_source_cohomologous`, and `EichlerRealizationPair.target_class_eq_of_source_class_eq`: quotient-level well-definedness, showing realized Hecke target classes respect source cohomology classes whenever the source boundary class lies in the named slash-commuting interface. **Proved.**
- `EichlerHeckeLift` and `EichlerHeckeLift.liftClass`: certificate-style absolute Hecke action criterion. Any analytic construction that selects cocycle targets matching `heckeCochainOp` and satisfies the boundary slash-compatibility interface automatically descends to an additive endomorphism of Eichler cohomology. **Proved.**
- `EichlerHeckeLift.invariant_liftClass_intertwines`, `invariant_liftClass_fixed`, and `invariant_liftClass_zsmul`: absolute observer/eigenreadout descent. If a boundary-killing invariant intertwines the cocycle-level Hecke lift with an additive observable operator, fixed value, or integer eigenvalue, the same relation holds after quotient descent. **Proved.**
- `addHomIterate`, `zsmulAddHom`, `addHomIterate_intertwines`, `addHomIterate_eq_of_eq`, `addHomIterate_eq_zero_of_eq_zero`, `EichlerHeckeLift.invariant_liftClass_iterate_intertwines`, `invariant_liftClass_iterate_fixed`, and `invariant_liftClass_iterate_zsmul`: finite-rollout absolute observer dynamics. One-step observable laws lift to every finite Hecke iterate, including fixed and integer-eigenvalue readouts. **Proved.**
- `EichlerHeckeLift.invariant_liftClass_eq_of_lift_eq`, `invariant_liftClass_eq_zero_of_lift_eq_zero`, `invariant_liftClass_zsmul_eq_of_lift_eq`, and `invariant_liftClass_zsmul_eq_zero_of_lift_eq_zero`: absolute readout indistinguishability and readout kernels are stable under descended Hecke dynamics, including integer-eigenvalue readouts. **Proved.**
- `EichlerHeckeLift.invariant_liftClass_iterate_eq_of_lift_eq` and `invariant_liftClass_iterate_eq_zero_of_lift_eq_zero`: absolute readout indistinguishability and readout kernels remain stable under every finite Hecke rollout. **Proved.**
- `RelativeBoundaryCarrierHeckeCompatible`, `RelativeBoundaryClassHeckeCompatible`, `RelativeEichlerCohomologous_of_heckeCochainOp_eq_of_allowed_boundary`, and `EichlerRealizationPair.target_relative_class_eq_of_source_relative_class_eq`: relative/parabolic Hecke descent, showing realized Hecke targets are equal in the relative quotient whenever allowed boundary carriers stay allowed after `T_p` and satisfy the boundary slash-commutation interface. **Proved.**
- `RelativeEichlerHeckeLift` and `RelativeEichlerHeckeLift.liftClass`: a certificate-style Hecke action criterion. Any analytic construction that selects cocycle targets matching `heckeCochainOp` and preserves allowed boundaries automatically descends to an additive endomorphism of relative Eichler cohomology. **Proved.**
- `RelativeEichlerHeckeLift.invariant_liftClass_intertwines`, `invariant_liftClass_fixed`, and `invariant_liftClass_zsmul`: relative observer/eigenreadout descent. A cocycle-level observable law for a relative Hecke lift survives as the same observable law on the relative quotient. **Proved.**
- `RelativeEichlerHeckeLift.invariant_liftClass_iterate_intertwines`, `invariant_liftClass_iterate_fixed`, and `invariant_liftClass_iterate_zsmul`: finite-rollout relative observer dynamics. One-step relative observable laws lift to every finite Hecke iterate, including fixed and integer-eigenvalue readouts. **Proved.**
- `RelativeEichlerHeckeLift.invariant_liftClass_eq_of_lift_eq`, `invariant_liftClass_eq_zero_of_lift_eq_zero`, `invariant_liftClass_zsmul_eq_of_lift_eq`, and `invariant_liftClass_zsmul_eq_zero_of_lift_eq_zero`: relative readout indistinguishability and readout kernels are stable under descended Hecke dynamics, including integer-eigenvalue readouts. **Proved.**
- `RelativeEichlerHeckeLift.invariant_liftClass_iterate_eq_of_lift_eq` and `invariant_liftClass_iterate_eq_zero_of_lift_eq_zero`: relative readout indistinguishability and readout kernels remain stable under every finite Hecke rollout. **Proved.**
- `RelativeEichlerHeckeLift.ObserverSystem`, `ObserverSystem.lift_intertwines`, `iterate_intertwines`, `lift_eq_of_lift_eq`, `lift_eq_zero_of_lift_eq_zero`, `iterate_eq_of_lift_eq`, and `iterate_eq_zero_of_lift_eq_zero`: packaged relative observer systems bundle a boundary quotient, Hecke lift, readout invariant, observable dynamics, and the proof that readouts evolve correctly through finite rollouts. **Proved.**
- `RelativeEichlerHeckeLift.EigenObserverSystem`, `EigenObserverSystem.toObserverSystem`, `lift_zsmul`, `iterate_zsmul`, `lift_eq_of_lift_eq`, `lift_eq_zero_of_lift_eq_zero`, `iterate_eq_of_lift_eq`, and `iterate_eq_zero_of_lift_eq_zero`: packaged spectral observer systems specialize the observer-system interface to integer eigenreadouts. **Proved.**
- `ObserverSystem.restrictOfRefines`, `ObserverSystem.restrictOfRefines_lift_eq_lift_mapOfRefines`, `ObserverSystem.restrictOfRefines_lift_eq_lift_addEquivOfRefines`, `ObserverSystem.restrictOfRefines_iterate_intertwines`, `ObserverSystem.restrictOfRefines_lift_iterate_eq_lift_mapOfRefines_iterate`, `ObserverSystem.restrictOfRefines_lift_iterate_eq_lift_addEquivOfRefines_iterate`, `EigenObserverSystem.restrictOfRefines`, `EigenObserverSystem.restrictOfRefines_lift_eq_lift_mapOfRefines`, `EigenObserverSystem.restrictOfRefines_lift_eq_lift_addEquivOfRefines`, `EigenObserverSystem.restrictOfRefines_iterate_zsmul`, `EigenObserverSystem.restrictOfRefines_lift_iterate_eq_lift_mapOfRefines_iterate`, and `EigenObserverSystem.restrictOfRefines_lift_iterate_eq_lift_addEquivOfRefines_iterate`: packaged observers and eigenobservers pull back along boundary-condition refinements while preserving finite Hecke rollout laws and matching the original coarser observer after the canonical refinement map or mutual-refinement quotient equivalence. **Proved.**
- `ObserverSystem.addEquivOfRefines_lift_eq`, `ObserverSystem.addEquivOfRefines_lift_iterate_eq`, `ObserverSystem.addEquivOfRefines_observable_iterate_eq`, `EigenObserverSystem.addEquivOfRefines_lift_eq`, `EigenObserverSystem.addEquivOfRefines_lift_iterate_eq`, and `EigenObserverSystem.addEquivOfRefines_zsmul_iterate_eq`: mutually refined packaged observers have equivalent readouts and equivalent finite Hecke rollouts under the induced quotient equivalence, including matching observable and spectral-side rollouts. **Proved.**
- `zsmulAddHom_prod_iterate_apply`, `ObserverSystem.onInf`, `ObserverSystem.onSup`, `ObserverSystem.onInf_iterate_components`, `ObserverSystem.onSup_iterate_intertwines`, `EigenObserverSystem.onInf`, `EigenObserverSystem.onSup`, `EigenObserverSystem.onInf_iterate_zsmul_components`, and `EigenObserverSystem.onSup_iterate_zsmul`: packaged observer and eigenobserver systems now compose directly across meet/join boundary conditions, preserving finite-rollout component readouts, fused quotient readouts, and shared integer eigenlaws. **Proved.**
- `RelativeEichlerHeckeLift.zeroOnlyAddEquivCocycle_liftClass` and `liftClass_ofZeroOnly`: on the finest `zeroOnly` quotient, a descended relative Hecke lift is exactly its raw cocycle-level map under the additive equivalence with `EichlerCocycle`. **Proved.**
- `RelativeEichlerHeckeLift.mapOfRefines_liftClass`: naturality of descended relative Hecke maps with respect to boundary-condition refinement. If two comparable relative quotients use the same cocycle-level Hecke map, the refinement map commutes with the descended Hecke endomorphisms. **Proved.**
- `RelativeEichlerHeckeLift.addEquivOfRefines_liftClass`: Hecke naturality for additive equivalences induced by mutual boundary-condition refinement. **Proved.**
- `RelativeEichlerHeckeLift.onInf`, `onSup`, `infToProduct_liftClass_onInf`, and `productToSup_liftClass_onSup`: relative Hecke lift certificates combine over meet/join boundary conditions, and the descended Hecke maps commute with observer projection and quotient fusion. **Proved.**
- `RelativeEichlerHeckeLift.mapOfRefines_liftClass_iterate`, `addEquivOfRefines_liftClass_iterate`, `infToProduct_liftClass_onInf_iterate`, and `productToSup_liftClass_onSup_iterate`: finite-rollout naturality for refinement maps, quotient equivalences, meet projection, and join fusion. **Proved.**
- `prodMapAddHom`, `prodMapAddHom_iterate_apply`, `RelativeEichlerHeckeLift.pairOnInf_lift_liftClass_onInf`, `pairOnInf_liftClass_onInf_intertwines`, `pairOnInf_liftClass_onInf_zsmul`, `pairOnInf_liftClass_onInf_iterate_intertwines`, `pairOnInf_liftClass_onInf_iterate_zsmul`, `pairOnInf_lift_liftClass_onInf_iterate`, `pairOnInf_liftClass_onInf_iterate_intertwines_components`, `pairOnInf_liftClass_onInf_iterate_eq_of_lift_eq`, `pairOnInf_liftClass_onInf_iterate_eq_zero_of_lift_eq_zero`, `pairOnInf_liftClass_onInf_iterate_zsmul_eq_of_lift_eq`, and `pairOnInf_liftClass_onInf_iterate_zsmul_eq_zero_of_lift_eq_zero`: paired meet observers commute with combined meet Hecke dynamics through every finite rollout, with direct component-readout, componentwise observable-operator, shared integer-eigenvalue, indistinguishability, and kernel-stability laws. **Proved.**
- `RelativeEichlerHeckeLift.glueOnSup_lift_productToSup_liftClass_onSup`, `glueOnSup_liftClass_onSup_intertwines`, `glueOnSup_liftClass_onSup_zsmul`, `glueOnSup_liftClass_onSup_iterate_intertwines`, `glueOnSup_liftClass_onSup_iterate_zsmul`, `glueOnSup_lift_productToSup_liftClass_onSup_iterate`, `glueOnSup_liftClass_onSup_iterate_eq_of_lift_eq`, `glueOnSup_liftClass_onSup_iterate_eq_zero_of_lift_eq_zero`, `glueOnSup_liftClass_onSup_iterate_zsmul_eq_of_lift_eq`, and `glueOnSup_liftClass_onSup_iterate_zsmul_eq_zero_of_lift_eq_zero`: glued join observers commute with quotient fusion and combined join Hecke dynamics through every finite rollout, including direct fused-class readout, observable-operator, integer-eigenvalue, indistinguishability, and kernel-stability descent. **Proved.**
- `EichlerHeckeLift.toRelativeAll`, `toAbsolute_liftClass_toRelativeAll`, and `ofAbsoluteAll_liftClass`: the absolute Hecke lift and unrestricted relative Hecke lift commute under `allAddEquivAbsolute`, giving a formal commuting square between absolute and relative Hecke actions. **Proved.**
- `EichlerRealizationPair.hecke_cocycle`: explicit interface for the analytic Eichler-integral/Manin equivariance theorem.
- `heckeOp_period_polynomial`: `T_p` action on Eichler cocycles. **Proved from `EichlerRealizationPair.hecke_cocycle`;** the future first-principles work is to construct the concrete Eichler integral and prove that interface.

## What is not formalized

- **Table 4 optimality**: proving a K value is *minimal* requires exhaustive enumeration of all smaller trees — a computation, not a deduction.
- **EDL completeness**: the paper states EDL also generates all primitives but provides no explicit constructions.
- **Symbolic regression convergence** (Section 4.3): an empirical result from training experiments.

## Building

Requires [Lean 4](https://leanprover.github.io/lean4/doc/) and [Mathlib](https://leanprover-community.github.io/mathlib4_docs/).

```bash
lake update
lake build
```

## Attribution

The EML operator and the anti-diagonal F identity (the entry-point formula `e^x = (F(3x) − F(x) − log 3)/(F(2x) − F(x) − log 2) − 1` with `F(x) = exp(x) + log(x)`) are both due to **Andrzej Odrzywołek** — the former from his EML paper, the latter from his subsequent tweet announcement (May 2026). The algebraic structure, calculus, and fixed-point sections are original extensions by this project. The work in the anti-diagonal section is a Lean formalization of Odrzywołek's identity together with a set of structural extensions built on top of it (universal mechanism, cocycle framework, modular cocycles, von Mangoldt bridge, etc.). Please cite Odrzywołek's paper:

```
@article{odrzywołek2026eml,
  title={All elementary functions from a single binary operator},
  author={Odrzywołek, Andrzej},
  year={2026},
  eprint={2603.21852},
  archivePrefix={arXiv},
  primaryClass={cs.SC}
}
```

## License

MIT
