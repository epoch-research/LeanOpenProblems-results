import Submission.Mismatch371

/-!
# A finite gap bound for both comparison directions

The normalized logarithmic changes telescope, so an unconditional positive
lower bound for their mean absolute value would imply positive lower counts
of both actual comparison directions.  This file proves the finite and
conditional implications, not the required analytic lower bound itself.
It is independent of `Submission.Spec`.
-/

open Filter Finset
open scoped BigOperators Topology

noncomputable section

namespace Erdos371GapCounts

open Erdos371Mismatch

/-- The sum of actual logarithmic gaps telescopes, including at index zero. -/
theorem sum_logGap (N : ℕ) :
    (∑ n ∈ Finset.range N, logGap N n) =
      Real.log (Nat.maxPrimeFac N : ℝ) / Real.log N := by
  simp only [logGap, ← Finset.sum_div]
  rw [Finset.sum_range_sub (fun n => Real.log (Nat.maxPrimeFac n : ℝ)) N]
  simp

/-- The telescoped normalized gap lies between zero and one when `N≥2`. -/
theorem sum_logGap_bounds (N : ℕ) (hN : 2 ≤ N) :
    0 ≤ ∑ n ∈ Finset.range N, logGap N n ∧
      (∑ n ∈ Finset.range N, logGap N n) ≤ 1 := by
  have hlog : 0 < Real.log N := Real.log_pos (by exact_mod_cast hN)
  have hp1 : (1 : ℝ) ≤ (Nat.maxPrimeFac N : ℝ) := by
    exact_mod_cast one_le_maxPrimeFac (show 1 ≤ N by omega)
  have hpN : (Nat.maxPrimeFac N : ℝ) ≤ N := by
    exact_mod_cast (Nat.maxPrimeFac_le : Nat.maxPrimeFac N ≤ N)
  rw [sum_logGap]
  constructor
  · exact div_nonneg (Real.log_nonneg hp1) (le_of_lt hlog)
  · rw [div_le_iff₀ hlog]
    simpa using Real.log_le_log (by positivity : 0 < (Nat.maxPrimeFac N : ℝ)) hpN

/-- Predicting every comparison to be a fall makes exactly the rise count
many mistakes. -/
lemma all_fall_prediction_errors (N : ℕ) :
    (predictionErrorCount (fun _ => -1) N : ℝ) = Erdos371Aux.rise N := by
  unfold predictionErrorCount Erdos371Aux.rise Erdos371Truncated.actualSign
  congr 1
  congr 1
  ext n
  simp only [Finset.mem_filter, Finset.mem_range]
  split_ifs <;> simp_all

/-- Predicting every comparison to be a rise makes exactly the fall count
many mistakes, by the checked fact that actual consecutive factors never tie. -/
lemma all_rise_prediction_errors (N : ℕ) :
    (predictionErrorCount (fun _ => 1) N : ℝ) = Erdos371Aux.fall N := by
  unfold predictionErrorCount Erdos371Aux.fall
  congr 1
  congr 1
  ext n
  simp only [Finset.mem_filter, Finset.mem_range]
  have hne := Erdos371Aux.maxPrimeFac_succ_ne n
  unfold Erdos371Truncated.actualSign
  by_cases hlt : Nat.maxPrimeFac n < Nat.maxPrimeFac (n + 1)
  · have hnlt := not_lt_of_gt hlt
    simp [hlt, hnlt]
  · have hgt : Nat.maxPrimeFac (n + 1) < Nat.maxPrimeFac n := by omega
    simp [hlt, hgt]

/-- Twice the number of rises dominates the total normalized absolute gap. -/
theorem sum_abs_gap_le_twice_rise (N : ℕ) (hN : 2 ≤ N) :
    (∑ n ∈ Finset.range N, |logGap N n|) ≤ 2 * Erdos371Aux.rise N := by
  have h := general_log_gap_mismatch_bound (fun _ => -1) N hN (by
    intro n
    right
    norm_num)
  rw [all_fall_prediction_errors] at h
  simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul, sub_neg_eq_add,
    ← Finset.sum_div, Finset.sum_add_distrib] at h
  have hgap := (sum_logGap_bounds N hN).1
  linarith

/-- Twice the number of falls, plus one endpoint unit, dominates the total
normalized absolute gap. -/
theorem sum_abs_gap_le_twice_fall_add_one (N : ℕ) (hN : 2 ≤ N) :
    (∑ n ∈ Finset.range N, |logGap N n|) ≤ 2 * Erdos371Aux.fall N + 1 := by
  have h := general_log_gap_mismatch_bound (fun _ => 1) N hN (by
    intro n
    left
    norm_num)
  rw [all_rise_prediction_errors] at h
  simp only [Int.cast_one, one_mul, ← Finset.sum_div, Finset.sum_sub_distrib] at h
  have hgap := (sum_logGap_bounds N hN).2
  linarith

/-- A lower bound on mean absolute logarithmic gaps forces positive lower
proportions of both actual rises and actual falls.  The gap lower bound is
an explicit hypothesis. -/
theorem eventual_rise_and_fall_lower_of_gap (c ε : ℝ) (hε : 0 < ε)
    (hgap : ∀ᶠ N : ℕ in atTop, c ≤ meanAbsGap N) :
    ∀ᶠ N : ℕ in atTop,
      (c - ε) / 2 ≤ Erdos371Aux.rise N / N ∧
      (c - ε) / 2 ≤ Erdos371Aux.fall N / N := by
  have hinv : ∀ᶠ N : ℕ in atTop, (1 : ℝ) / N < ε :=
    (tendsto_one_div_atTop_nhds_zero_nat :
      Tendsto (fun N : ℕ => (1 : ℝ) / N) atTop (𝓝 0)).eventually (eventually_lt_nhds hε)
  filter_upwards [hgap, hinv, eventually_ge_atTop (2 : ℕ)] with N hg hi hN
  have hpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hr := sum_abs_gap_le_twice_rise N hN
  have hf := sum_abs_gap_le_twice_fall_add_one N hN
  unfold meanAbsGap at hg
  have hr' : (∑ n ∈ Finset.range N, |logGap N n|) / N ≤
      2 * (Erdos371Aux.rise N / N) := by
    apply (div_le_iff₀ hpos).2
    field_simp
    linarith
  have hf' : (∑ n ∈ Finset.range N, |logGap N n|) / N ≤
      2 * (Erdos371Aux.fall N / N) + 1 / N := by
    apply (div_le_iff₀ hpos).2
    field_simp
    linarith
  constructor <;> linarith

/-- An eighth-power rational upper approximation to a logarithm. -/
lemma log_le_eighth_power {z t : ℝ} (hz : 0 < z) (ht : 1 ≤ t) (hzt : z ≤ t ^ 8) :
    Real.log z ≤ 8 * (t - 1) := by
  have ht0 : 0 < t := by linarith
  calc
    Real.log z ≤ Real.log (t ^ 8) := Real.log_le_log hz hzt
    _ = 8 * Real.log t := by rw [Real.log_pow]; norm_num
    _ ≤ 8 * (t - 1) := by have h := Real.log_le_sub_one_of_pos ht0; linarith

lemma logM_lower : (38 : ℝ) / 169 ≤ Real.log (94 / 75) := by
  have h := Real.le_log_one_add_of_nonneg (show (0 : ℝ) ≤ 19 / 75 by norm_num)
  convert h using 1 <;> norm_num

lemma logM_upper : Real.log (94 / 75 : ℝ) ≤ 8 * (257157 / 250000 - 1) := by
  apply log_le_eighth_power <;> norm_num

lemma logK_upper : Real.log (125 / 94 : ℝ) ≤ 8 * (103627 / 100000 - 1) := by
  apply log_le_eighth_power <;> norm_num

lemma logL_upper : Real.log (17 / 13 : ℝ) ≤ 8 * (517051 / 500000 - 1) := by
  apply log_le_eighth_power <;> norm_num

/-- The explicit logarithmic constant in the paper gap estimate is strictly
larger than `9/5000`. This proves the numerical estimate itself; it does not
prove the prime-counting or progression estimates to which it is applied. -/
theorem explicit_gap_constant_gt :
    (9 : ℝ) / 5000 <
      Real.log (94 / 75) * (1 - Real.log (94 / 75) / 2 -
        Real.log (125 / 94) - Real.log (17 / 13)) / 40 := by
  let M : ℝ := Real.log (94 / 75)
  let K : ℝ := Real.log (125 / 94)
  let L : ℝ := Real.log (17 / 13)
  let m : ℝ := 38 / 169
  let U : ℝ := 8 * (257157 / 250000 - 1)
  let V : ℝ := 8 * (103627 / 100000 - 1)
  let W : ℝ := 8 * (517051 / 500000 - 1)
  have hm : m ≤ M := logM_lower
  have hU : M ≤ U := logM_upper
  have hV : K ≤ V := logK_upper
  have hW : L ≤ W := logL_upper
  have hb : 1 - U / 2 - V - W ≤ 1 - M / 2 - K - L := by
    calc
      _ ≤ 1 - M / 2 - V - W := by gcongr
      _ ≤ 1 - M / 2 - K - W := by gcongr
      _ ≤ 1 - M / 2 - K - L := by gcongr
  have hb0 : 0 ≤ 1 - U / 2 - V - W := by dsimp [U, V, W]; norm_num
  have hM0 : 0 ≤ M := by
    have hm0 : (0 : ℝ) ≤ m := by dsimp [m]; norm_num
    exact le_trans hm0 hm
  have hprod := mul_le_mul hm hb hb0 hM0
  have hr : (9 : ℝ) / 5000 < m * (1 - U / 2 - V - W) / 40 := by
    dsimp [m, U, V, W]
    norm_num
  change (9 : ℝ) / 5000 < M * (1 - M / 2 - K - L) / 40
  linarith

/-- The rational arithmetic behind the explicit paper bound in
`Erdos371FurtherNotes.md`. This checks the numerical inequality, not the
analytic Mertens estimate. -/
theorem rational_gap_constant_check :
    let lm : ℚ := 19 / 75 - (19 / 75 : ℚ)^2 / 2
    let um : ℚ := lm + (19 / 75 : ℚ)^3 / 3
    let uk : ℚ := 31 / 94 - (31 / 94 : ℚ)^2 / 2 + (31 / 94 : ℚ)^3 / 3
    let ul : ℚ := 4 / 13 - (4 / 13 : ℚ)^2 / 2 + (4 / 13 : ℚ)^3 / 3
    lm * (1 - um / 2 - uk - ul) =
        473146415352771269 / 6495479160117187500 ∧
      lm * (1 - um / 2 - uk - ul) / 40 > 9 / 5000 := by
  norm_num

end Erdos371GapCounts

#print axioms Erdos371GapCounts.sum_logGap
#print axioms Erdos371GapCounts.sum_abs_gap_le_twice_rise
#print axioms Erdos371GapCounts.sum_abs_gap_le_twice_fall_add_one
#print axioms Erdos371GapCounts.eventual_rise_and_fall_lower_of_gap
#print axioms Erdos371GapCounts.rational_gap_constant_check
#print axioms Erdos371GapCounts.explicit_gap_constant_gt
