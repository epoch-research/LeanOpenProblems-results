import Submission.GPY.LogWindowBounds

/-!
# Weaker local GPY inputs for logarithmic windows

The two propositions in this file are **unproved hypotheses**, not axioms.
They ask for the GPY local divisor-sum evaluations only when the tuple
window is `O(log R)`, which is all the detector needs.  This is weaker than
the earlier pointwise hypotheses for all `H ≤ R`.
-/

open Filter Real Finset
open scoped Topology BigOperators
namespace GPY.LogLocalInput
open GPY.LocalUniformInput GPY.LocalScaling GPY.TupleShiftSets GPY.SingularConvergence

/-- Unproved local mass evaluation, uniform only for logarithmic windows. -/
def LogWindowMassEvaluation : Prop :=
  ∀ (k ell : ℕ), 0 < k → ∀ (A : ℝ), 0 < A → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ R : ℕ in atTop, ∀ H : ℕ, (H : ℝ) ≤ A * Real.log (R : ℝ) →
      ∀ S ∈ tupleWindow H k,
        |pointMass R k ell S - pointMassConstant k ell * singularSeries S| ≤ ε

/-- Unproved inside/outside local prime evaluations, uniform only for
logarithmic windows. -/
def LogWindowPrimeEvaluations : Prop :=
  ∀ (k ell : ℕ), 0 < k → ∀ (A : ℝ), 0 < A → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ R : ℕ in atTop, ∀ H : ℕ, (H : ℝ) ≤ A * Real.log (R : ℝ) →
      ∀ S ∈ tupleWindow H k,
        (∀ h ∈ S,
          |pointInside R k ell h S - pointInsideConstant k ell * singularSeries S| ≤ ε) ∧
        (∀ h ∈ Finset.Icc 1 H \ S,
          |pointOutside R k ell h S -
            pointMassConstant k ell * singularSeries (insert h S)| ≤ ε)

/-- A fixed multiple of `log R` is eventually below `R`. -/
theorem eventually_log_window_le_level (A : ℝ) (hA : 0 < A) :
    ∀ᶠ R : ℕ in atTop, A * Real.log (R : ℝ) ≤ (R : ℝ) := by
  have h := Real.isLittleO_log_id_atTop.bound (show 0 < 1 / A by positivity)
  have h' := tendsto_natCast_atTop_atTop.eventually h
  filter_upwards [h'] with R hR
  have hlog : 0 ≤ Real.log (R : ℝ) := Real.log_natCast_nonneg R
  have hR0 : 0 ≤ (R : ℝ) := Nat.cast_nonneg R
  simp only [Real.norm_eq_abs, abs_of_nonneg hlog, abs_of_nonneg hR0, id_eq] at hR
  have hm := mul_le_mul_of_nonneg_left hR hA.le
  have he : A * ((1 / A) * (R : ℝ)) = R := by field_simp
  linarith

/-- The previously isolated stronger mass input implies the logarithmic
window version. -/
theorem log_mass_of_uniform (hmass : UniformLocalMassEvaluation) : LogWindowMassEvaluation := by
  intro k ell hk A hA ε hε
  filter_upwards [hmass k ell hk ε hε, eventually_log_window_le_level A hA] with R hR hlog H hH
  have hHR : H ≤ R := by exact_mod_cast hH.trans hlog
  exact hR H hHR

/-- The previously isolated stronger prime input implies the logarithmic
window version. -/
theorem log_prime_of_uniform (hprime : UniformLocalPrimeEvaluations) : LogWindowPrimeEvaluations := by
  intro k ell hk A hA ε hε
  filter_upwards [hprime k ell hk ε hε, eventually_log_window_le_level A hA] with R hR hlog H hH
  have hHR : H ≤ R := by exact_mod_cast hH.trans hlog
  exact hR H hHR

#print axioms eventually_log_window_le_level
#print axioms log_mass_of_uniform
#print axioms log_prime_of_uniform
end GPY.LogLocalInput
