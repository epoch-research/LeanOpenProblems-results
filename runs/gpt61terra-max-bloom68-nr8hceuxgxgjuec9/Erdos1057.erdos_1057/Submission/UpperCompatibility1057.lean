import Submission.LambdaAsymptotic1057

/-!
# Compatibility of the upper bound with exponent-one growth

The verified Carmichael upper bound is sublinear, but its logarithmic exponent
still tends to one. These statements do not prove any lower bound for the
Carmichael counting function and do not settle the conjecture.
-/

open Real Filter Asymptotics
open scoped Topology Asymptotics

namespace Erdos1057UpperCompatibility

/-- The explicit upper-bound model, used for comparison only. -/
noncomputable def upperModel (X : ℝ) : ℝ :=
  3 * X * Real.exp (-(1 / 100 : ℝ) * Real.log X *
    Real.log (Real.log (Real.log X)) / Real.log (Real.log X))

/-- The ratio of the iterated logarithms in the saving tends to zero. -/
theorem iterated_log_ratio_tendsto_zero :
    Tendsto (fun X : ℝ ↦ Real.log (Real.log (Real.log X)) /
      Real.log (Real.log X)) atTop (𝓝 0) := by
  have h := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop)
  simpa only [Function.comp_def, id_eq] using h

/-- The sharp upper estimate alone is compatible with exponent-one growth. -/
theorem upperModel_log_ratio_tendsto_one :
    Tendsto (fun X : ℝ ↦ Real.log (upperModel X) / Real.log X) atTop (𝓝 1) := by
  have hconst : Tendsto (fun X : ℝ ↦ Real.log 3 / Real.log X) atTop (𝓝 0) :=
    Real.tendsto_log_atTop.const_div_atTop (Real.log 3)
  have hlim : Tendsto (fun X : ℝ ↦ 1 + Real.log 3 / Real.log X -
      (1 / 100 : ℝ) * (Real.log (Real.log (Real.log X)) / Real.log (Real.log X)))
      atTop (𝓝 1) := by
    have h1 : Tendsto (fun _ : ℝ ↦ (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    have h := (h1.add hconst).sub
      (iterated_log_ratio_tendsto_zero.const_mul (1 / 100 : ℝ))
    simpa using h
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with X hX
  have hXpos : 0 < X := by linarith
  have hlog : Real.log X ≠ 0 := (Real.log_pos hX).ne'
  have hexp : Real.exp (-(1 / 100 : ℝ) * Real.log X *
      Real.log (Real.log (Real.log X)) / Real.log (Real.log X)) ≠ 0 := Real.exp_ne_zero _
  unfold upperModel
  rw [Real.log_mul (mul_ne_zero (by norm_num) (ne_of_gt hXpos)) hexp,
      Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) (ne_of_gt hXpos), Real.log_exp]
  field_simp [hlog]
  ring

/-- The previously verified counting theorem is bounded by this model. -/
theorem counting_eventually_le_upperModel :
    ∀ᶠ X : ℝ in atTop, Erdos1057.carmichaelCounting X ≤ upperModel X := by
  simpa only [upperModel] using
    Erdos1057LambdaAsymptotic.eventually_carmichaelCounting_le_lambda_bound

#print axioms counting_eventually_le_upperModel
#print axioms iterated_log_ratio_tendsto_zero
#print axioms upperModel_log_ratio_tendsto_one
end Erdos1057UpperCompatibility
