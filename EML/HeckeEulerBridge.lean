/-
  # Hecke / Euler-factor bridge

  The two-mode annihilating recurrence from `TwoModeExtraction` has the same
  algebraic shape as a local Hecke/Euler recurrence.  If the local Satake
  parameters are `α` and `β`, then the trace and determinant are

      T = α + β,    D = αβ,

  and every linear combination of the two modes satisfies

      s(n+2) - T s(n+1) + D s(n) = 0.

  This file isolates that algebraic skeleton, without asserting the analytic
  hypotheses needed for actual modular forms.
-/

import EML.TwoModeExtraction
import Mathlib.Tactic

namespace EML.Identities

namespace HeckeEulerBridge

variable {K : Type*} [Field K]

/-- Satake trace parameter.  For a Hecke eigenform this is the local
    eigenvalue-like coefficient. -/
def satakeTrace (alpha beta : K) : K :=
  alpha + beta

/-- Satake determinant parameter.  For modular forms this corresponds to the
    central-character/weight factor at the prime. -/
def satakeDet (alpha beta : K) : K :=
  alpha * beta

/-- The second-order local Euler/Hecke recurrence. -/
def EulerLocalRecurrence (trace det : K) (s : ℕ → K) : Prop :=
  ∀ n, s (n + 2) - trace * s (n + 1) + det * s n = 0

/-- A local two-Satake-parameter mode. -/
def satakeLinearCombo (u v alpha beta : K) (n : ℕ) : K :=
  u * alpha ^ n + v * beta ^ n

/-- Power sums are the special case with both coefficients equal to one. -/
def satakePowerSum (alpha beta : K) (n : ℕ) : K :=
  satakeLinearCombo 1 1 alpha beta n

/-- A linear combination of two Satake modes satisfies the Euler/Hecke local
    recurrence with trace `α+β` and determinant `αβ`. -/
theorem satakeLinearCombo_eulerLocalRecurrence
    (u v alpha beta : K) :
    EulerLocalRecurrence (satakeTrace alpha beta) (satakeDet alpha beta)
      (satakeLinearCombo u v alpha beta) := by
  intro n
  unfold satakeLinearCombo satakeTrace satakeDet
  rw [show n + 2 = (n + 1) + 1 by omega, pow_succ]
  rw [pow_succ, pow_succ]
  ring

/-- Power sums of Satake parameters satisfy the same local recurrence. -/
theorem satakePowerSum_eulerLocalRecurrence
    (alpha beta : K) :
    EulerLocalRecurrence (satakeTrace alpha beta) (satakeDet alpha beta)
      (satakePowerSum alpha beta) := by
  simpa [satakePowerSum] using
    satakeLinearCombo_eulerLocalRecurrence (1 : K) (1 : K) alpha beta

/-- Next-term form of the local recurrence. -/
theorem satakeLinearCombo_next
    (u v alpha beta : K) (n : ℕ) :
    satakeLinearCombo u v alpha beta (n + 2) =
      satakeTrace alpha beta * satakeLinearCombo u v alpha beta (n + 1)
        - satakeDet alpha beta * satakeLinearCombo u v alpha beta n := by
  unfold satakeLinearCombo satakeTrace satakeDet
  rw [show n + 2 = (n + 1) + 1 by omega, pow_succ]
  rw [pow_succ, pow_succ]
  ring

/-- The quadratic Euler denominator factors through the Satake parameters. -/
theorem eulerQuadratic_factor (alpha beta X : K) :
    1 - satakeTrace alpha beta * X + satakeDet alpha beta * X ^ 2 =
      (1 - alpha * X) * (1 - beta * X) := by
  simp [satakeTrace, satakeDet]
  ring

/-- The two-mode cocycle-corrected observation from `TwoModeExtraction` is
    exactly an Euler/Hecke local recurrence with Satake parameters `λ, μ`. -/
theorem correctedDiff_eulerLocalRecurrence
    {F c : ℕ → K} {a b lam mu : K}
    (hF : ∀ n,
      F n = TwoModeExtraction.twoModeTarget a b lam mu n + c n) :
    EulerLocalRecurrence (satakeTrace lam mu) (satakeDet lam mu)
      (TwoModeExtraction.correctedDiff F c) := by
  intro n
  unfold satakeTrace satakeDet
  exact TwoModeExtraction.correctedDiff_observation_annihilating
    (F := F) (c := c) (a := a) (b := b) (lam := lam) (mu := mu) hF n

end HeckeEulerBridge

end EML.Identities
