import Submission.StarWindowScaleBounds

/-!
# Positive finite preprocessing probability budget

The scalar MGF count is `2^16 N(Q+1)`. Selection has two tails with exponent
`-pN/64`. The unchanged Markov debt allowance is `97/1600 < 1/16`. These
are numerical estimates only; no conditioning on future success is used.
-/

set_option linter.unusedSectionVars false
set_option maxHeartbeats 0
open Filter Topology
noncomputable section
namespace StarWindowCutoff
open ScaleData

lemma bound_exp_neg_s : UniformBound (fun D => Real.exp (-D.s)) (-100) 0 := by
  apply (UniformBound.rpow (-100)).mono
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with h hh N hw
  let D := scaleData N h
  have h0 := D.h_pos hh
  have hN := D.order_pos hh hw
  have hQ : 0 ≤ (D.Q : ℝ) := Nat.cast_nonneg _
  have hNh : D.h ≤ (D.N : ℝ) := by
    change h ≤ (N : ℝ)
    linarith [hw.1]
  have harg : D.h ≤ 64 * (D.N : ℝ) * ((D.Q : ℝ) + 1) := by
    nlinarith [mul_nonneg hN.le hQ]
  have hlog := Real.log_le_log h0 harg
  have hs : 100 * Real.log D.h ≤ D.s := by unfold s; linarith
  change |Real.exp (-D.s)| ≤ |D.h ^ (-100 : ℝ)|
  rw [abs_of_pos (Real.exp_pos _), abs_of_pos (Real.rpow_pos_of_pos h0 _)]
  calc
    Real.exp (-D.s) ≤ Real.exp (-(100 * Real.log D.h)) := Real.exp_le_exp.mpr (by linarith)
    _ = D.h ^ (-100 : ℝ) := by
      rw [Real.rpow_def_of_pos h0]
      congr 1
      ring

lemma bound_scalar_failure : UniformBound ScaleData.scalarFailure (-48999 / 500) 0 := by
  have hp := ((bound_N.smul (2 ^ 16)).mul bound_Q_add_one).mul bound_exp_neg_s
  convert hp using 1 <;> (try funext D) <;> norm_num [scalarFailure]

/-- An elementary inverse-order upper bound for both exponential selection tails. -/
lemma selectedFailure_le (D : ScaleData) (hN : 0 < (D.N : ℝ)) :
    D.selectedFailure ≤ (128 / p) * (1 / (D.N : ℝ)) := by
  have hp := p_pos
  have hz : 0 < p * (D.N : ℝ) / 64 := by positivity
  have he : p * (D.N : ℝ) / 64 ≤ Real.exp (p * (D.N : ℝ) / 64) := by
    linarith [Real.add_one_le_exp (p * (D.N : ℝ) / 64)]
  have hi := one_div_le_one_div_of_le hz he
  unfold selectedFailure
  rw [show -p * (D.N : ℝ) / 64 = -(p * (D.N : ℝ) / 64) by ring, Real.exp_neg]
  calc
    2 * (Real.exp (p * (D.N : ℝ) / 64))⁻¹ ≤ 2 * (1 / (p * (D.N : ℝ) / 64)) := by
      simpa only [one_div] using mul_le_mul_of_nonneg_left hi (by norm_num : (0 : ℝ) ≤ 2)
    _ = (128 / p) * (1 / (D.N : ℝ)) := by ring

lemma bound_selected_failure : UniformBound ScaleData.selectedFailure (-1) 0 := by
  apply (bound_inv_N.smul (128 / p)).mono
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with h hh N hw
  let D := scaleData N h
  have hN := D.order_pos hh hw
  have hp := p_pos
  have hs : 0 ≤ D.selectedFailure := by unfold selectedFailure; positivity
  change |D.selectedFailure| ≤ |(128 / p) * (1 / (D.N : ℝ))|
  rw [abs_of_nonneg hs, abs_of_nonneg (by positivity)]
  exact selectedFailure_le D hN

lemma eventually_scalar_probability : UniformEventually (fun D => D.scalarFailure < 1 / 32) :=
  bound_scalar_failure.lt (by norm_num) (by norm_num)

lemma eventually_selected_probability : UniformEventually (fun D => D.selectedFailure < 1 / 32) :=
  bound_selected_failure.lt (by norm_num) (by norm_num)

lemma markov_probability : (97 / 1600 : ℝ) < 1 / 16 := by norm_num

lemma preprocessing_budget (D : ScaleData)
    (hs : D.scalarFailure < 1 / 32) (ht : D.selectedFailure < 1 / 32)
    (hm : D.P6 + D.C6 < 1 / 16) :
    D.preprocessingFailure < 1 / 4 ∧ 0 < 1 - D.preprocessingFailure := by
  unfold preprocessingFailure
  constructor <;> linarith [markov_probability]

/-- The full failure allowance is nonnegative, hence the positive budget is finite
and at most one, as required for a finite-law existence argument. -/
lemma preprocessingFailure_nonneg (D : ScaleData) : 0 ≤ D.preprocessingFailure := by
  have hs : 0 ≤ D.scalarFailure := by unfold scalarFailure; positivity
  have ht : 0 ≤ D.selectedFailure := by unfold selectedFailure; positivity
  unfold preprocessingFailure
  linarith [D.P6_nonneg, D.C6_nonneg]

end StarWindowCutoff
