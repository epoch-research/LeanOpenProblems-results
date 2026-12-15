import Submission.GPY.LocalScaling
import Submission.GPY.Gallagher

/-!
# Precise pointwise GPY local-divisor inputs

The two propositions below are **not proved and are not axioms**.  They
isolate the remaining local divisor-sum analysis: uniform in all `k`-sets
inside `[1,H]` with `H ≤ R`, the explicit finite lcm/root sums have the
usual GPY singular-series main terms.  The prime proposition has separate
inside/outside formulas.  These statements do not assert anything about the
distribution of primes; the latter is the independent maximal BV input.
-/

open Filter Real Finset
open scoped Topology BigOperators

namespace GPY.LocalUniformInput

open GPY.Bridge GPY.Detector GPY.DivisorExpansion GPY.Unweighted GPY.MomentComponents
open GPY.ScaleBounds GPY.TupleShiftSets GPY.LocalScaling GPY.SingularConvergence

/-- **Unproved pointwise local mass evaluation.** The error tends to zero
uniformly for all `k`-subsets of every window of size `H ≤ R`. -/
def UniformLocalMassEvaluation : Prop :=
  ∀ (k ell : ℕ), 0 < k → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ R : ℕ in atTop, ∀ H : ℕ, H ≤ R →
      ∀ S ∈ tupleWindow H k,
        |pointMass R k ell S - pointMassConstant k ell * singularSeries S| ≤ ε

/-- **Unproved pointwise local prime evaluations.** Inside a tuple there is
one extra `log R` and the constant `pointInsideConstant`; outside, the
singular series is that of the enlarged set.  No BV assumption is included. -/
def UniformLocalPrimeEvaluations : Prop :=
  ∀ (k ell : ℕ), 0 < k → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ R : ℕ in atTop, ∀ H : ℕ, H ≤ R →
      ∀ S ∈ tupleWindow H k,
        (∀ h ∈ S,
          |pointInside R k ell h S - pointInsideConstant k ell * singularSeries S| ≤ ε) ∧
        (∀ h ∈ Finset.Icc 1 H \ S,
          |pointOutside R k ell h S -
            pointMassConstant k ell * singularSeries (insert h S)| ≤ ε)

/-- The floored power level tends to infinity. -/
theorem tendsto_level_atTop (δ : ℝ) (hδ : δ < 1 / 4) :
    Tendsto (level δ) atTop atTop := by
  have hα : 0 < (1 / 4 : ℝ) - δ := by linarith
  have hp : Tendsto (fun X : ℕ => (X : ℝ) ^ ((1 / 4 : ℝ) - δ)) atTop atTop :=
    (tendsto_rpow_atTop hα).comp tendsto_natCast_atTop_atTop
  change Tendsto (fun X : ℕ => ⌊(X : ℝ) ^ ((1 / 4 : ℝ) - δ)⌋₊) atTop atTop
  exact (tendsto_nat_floor_atTop (α := ℝ)).comp hp

/-- For fixed positive window parameter and subcritical `δ`, the logarithmic
window is eventually no larger than the floored GPY sieve level. -/
theorem eventually_window_le_level (eta δ : ℝ) (heta : 0 < eta) (hδ : δ < 1 / 4) :
    ∀ᶠ X : ℕ in atTop, window eta X ≤ level δ X := by
  let α : ℝ := (1 / 4 : ℝ) - δ
  have hα : 0 < α := by dsimp [α]; linarith
  have hsmall : Tendsto (fun X : ℕ => Real.log (X : ℝ) / (X : ℝ) ^ α) atTop (𝓝 0) := by
    have h := (isLittleO_log_rpow_rpow_atTop (1 : ℝ) hα).tendsto_div_nhds_zero
    simpa only [Function.comp_def, Real.rpow_one] using h.comp tendsto_natCast_atTop_atTop
  have hsmall' : Tendsto (fun X : ℕ => eta * Real.log (X : ℝ) / (X : ℝ) ^ α)
      atTop (𝓝 0) := by
    simpa only [mul_div_assoc, mul_zero] using hsmall.const_mul eta
  have hpow : Tendsto (fun X : ℕ => (X : ℝ) ^ α) atTop atTop :=
    (tendsto_rpow_atTop hα).comp tendsto_natCast_atTop_atTop
  have hsmallEvent := hsmall'.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))
  filter_upwards [eventually_ge_atTop 1, hpow.eventually_ge_atTop 2, hsmallEvent] with X hX hPX hsmallX
  have hXpos : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hPpos : 0 < (X : ℝ) ^ α := Real.rpow_pos_of_pos hXpos _
  have hratio := (div_lt_iff₀ hPpos).mp hsmallX
  have hfloorWin : (window eta X : ℝ) ≤ eta * Real.log (X : ℝ) :=
    Nat.floor_le (mul_nonneg heta.le (Real.log_natCast_nonneg X))
  have hfloorLevel : (X : ℝ) ^ α < (level δ X : ℝ) + 1 := by
    simpa [level, α] using Nat.lt_floor_add_one ((X : ℝ) ^ α)
  have hlt : (window eta X : ℝ) < (level δ X : ℝ) := by linarith
  exact (Nat.cast_lt.mp hlt).le

#print axioms tendsto_level_atTop
#print axioms eventually_window_le_level

end GPY.LocalUniformInput
