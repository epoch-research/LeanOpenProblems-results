import Submission.StarWindowScaleBounds

/-!
# Every old gate, uniformly in the original order window

The normalized exponents include the tight shared column `-1/4000` and the
RETUNED taboo/bulk exponents `-931/1000` and `-951/1000`. Each theorem below
is an eventual all-real, all-admissible-orders statement.
-/

set_option linter.unusedSectionVars false
set_option maxHeartbeats 0
open Filter Topology
noncomputable section
namespace StarWindowCutoff
open ScaleData

lemma bound_mass : UniformBound
    (fun D => 4 * D.h ^ (-1 / 200 : ℝ) + 4 * D.h ^ (-1 / 400 : ℝ)) (-1 / 400) 0 :=
  (((UniformBound.rpow (-1 / 200)).smul 4).weaken (by norm_num) le_rfl).add
    ((UniformBound.rpow (-1 / 400)).smul 4)

lemma bound_qr_bill : UniformBound (fun D => 2 * (D.q : ℝ) / D.h) (-1 / 800) 0 := by
  convert (bound_q.smul 2).mul bound_inv_h using 1 <;> norm_num [div_eq_mul_inv]

lemma bound_exception_bill : UniformBound
    (fun D => 8 * ((D.N : ℝ) / D.h) * D.h ^ (-3 / 800 : ℝ)) (-11 / 4000) 0 := by
  convert ((bound_N.mul bound_inv_h).smul 8).mul (UniformBound.rpow (-3 / 800)) using 1
    <;> norm_num [div_eq_mul_inv]

lemma bound_selected_ratio : UniformBound (fun D => D.s / (D.N : ℝ)) (-1) 1 := by
  convert bound_s.mul bound_inv_N using 1 <;> norm_num [div_eq_mul_inv]

lemma bound_source_diet : UniformBound
    (fun D => 2 * D.s / D.d0 + 8 * D.Bret / D.h) (-1 / 400) 1 := by
  have hfirst : UniformBound (fun D => 2 * D.s / D.d0) (-199 / 200) 1 := by
    convert (bound_s.smul 2).mul bound_inv_d0 using 1 <;> norm_num [div_eq_mul_inv]
  have hsecond : UniformBound (fun D => 8 * D.Bret / D.h) (-1 / 400) 1 := by
    convert (bound_Bret.smul 8).mul bound_inv_h using 1 <;> norm_num [div_eq_mul_inv]
  exact (hfirst.weaken (by norm_num) le_rfl).add hsecond

lemma bound_shared_palette : UniformBound
    (fun D => (D.t + D.Bret + D.s) / (D.q : ℝ)) (-1 / 800) 1 := by
  have hnum := ((bound_t.weaken le_rfl (by omega)).add bound_Bret).add
    (bound_s.weaken (by norm_num) le_rfl)
  convert hnum.mul bound_inv_q using 1 <;> norm_num [div_eq_mul_inv]

lemma bound_weighted_column : UniformBound
    (fun D => (D.N : ℝ) * D.Bret / ((D.q : ℝ) * D.h)) (-1 / 4000) 1 := by
  convert ((bound_N.mul bound_Bret).mul bound_inv_q).mul bound_inv_h using 1
    <;> norm_num [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm]

lemma bound_small_risk : UniformBound (fun D => D.Rsm * D.s) (-969 / 1000) 3 := by
  convert bound_Rsm.mul bound_s using 1; norm_num

lemma bound_reservoir_ratio : UniformBound
    (fun D => (2 ^ 32 : ℝ) * Real.log (8192 * (D.N : ℝ)) / D.g) (-969 / 1000) 3 := by
  convert (bound_log_reservoir.smul (2 ^ 32)).mul bound_inv_g using 1
    <;> norm_num [div_eq_mul_inv]

lemma bound_taboo_ratio : UniformBound
    (fun D => (D.kStar : ℝ) * ((D.ell : ℝ) + 1) / D.g) (-931 / 1000) 5 := by
  convert (bound_kStar.mul bound_ell_add_one).mul bound_inv_g using 1
    <;> norm_num [div_eq_mul_inv]

lemma bound_bulk_compensator : UniformBound
    (fun D => 512 * (D.ell : ℝ) * D.Q * D.kStar / D.dStar ^ 2) (-951 / 1000) 3 := by
  convert (((bound_ell.smul 512).mul bound_Q).mul bound_kStar).mul (bound_inv_dStar.pow 2) using 1
    <;> norm_num [div_eq_mul_inv, mul_pow]

lemma bound_gap_ratio : UniformBound (fun D => D.gamma / D.d0) (-1 / 40) 0 := by
  convert bound_gamma.mul bound_inv_d0 using 1 <;> norm_num [div_eq_mul_inv]

lemma eventually_mass : UniformEventually (fun D => StarWindow.CoreMassGate D.h) :=
  bound_mass.le (by norm_num) (by norm_num)

lemma eventually_qr_bill : UniformEventually (fun D => 2 * (D.q : ℝ) / D.h ≤ 1) :=
  bound_qr_bill.le (by norm_num) (by norm_num)

lemma eventually_exception_bill : UniformEventually
    (fun D => 8 * ((D.N : ℝ) / D.h) * D.h ^ (-3 / 800 : ℝ) ≤ 1) :=
  bound_exception_bill.le (by norm_num) (by norm_num)

lemma eventually_selected_size : UniformEventually (fun D => 100 * D.s ≤ p * (D.N : ℝ) / 4) := by
  have he := bound_selected_ratio.le (by norm_num) (div_pos p_pos (by norm_num : (0 : ℝ) < 400))
  filter_upwards [he, eventually_ge_atTop (1 : ℝ)] with h he hh N hw
  let D := scaleData N h
  have hN := D.order_pos hh hw
  have hr : D.s / (D.N : ℝ) ≤ p / 400 := he N hw
  have hm := (div_le_iff₀ hN).mp hr
  change 100 * D.s ≤ p * (D.N : ℝ) / 4
  nlinarith

lemma eventually_source_diet : UniformEventually
    (fun D => 2 * D.s / D.d0 + 8 * D.Bret / D.h ≤ p) :=
  bound_source_diet.le (by norm_num) p_pos

lemma eventually_shared_palette : UniformEventually
    (fun D => (D.t + D.Bret + D.s) / D.q ≤ 1 / (2 ^ 18 : ℝ)) :=
  bound_shared_palette.le (by norm_num) (by positivity)

lemma eventually_weighted_column : UniformEventually
    (fun D => (D.N : ℝ) * D.Bret / ((D.q : ℝ) * D.h) ≤ 1 / (2 ^ 14 : ℝ)) :=
  bound_weighted_column.le (by norm_num) (by positivity)

lemma eventually_small_risk : UniformEventually (fun D => D.Rsm * D.s ≤ 1 / (2 ^ 24 : ℝ)) :=
  bound_small_risk.le (by norm_num) (by positivity)

lemma eventually_reservoir_log : UniformEventually
    (fun D => (2 ^ 32 : ℝ) * Real.log (8192 * (D.N : ℝ)) ≤ D.g) := by
  filter_upwards [bound_reservoir_ratio.le (by norm_num) (by norm_num : (0 : ℝ) < 1),
    eventually_ge_atTop (1 : ℝ)] with h he hh N hw
  let D := scaleData N h
  have hg := D.g_pos (D.h_pos hh) (D.order_pos hh hw)
  have hr := (div_le_iff₀ hg).mp (he N hw)
  simpa only [one_mul] using hr

lemma eventually_taboo : UniformEventually
    (fun D => (D.kStar : ℝ) * ((D.ell : ℝ) + 1) ≤ D.g / (2 ^ 15 : ℝ)) := by
  filter_upwards [bound_taboo_ratio.le (by norm_num) (by positivity : (0 : ℝ) < 1 / 2 ^ 15),
    eventually_ge_atTop (1 : ℝ)] with h he hh N hw
  let D := scaleData N h
  have hg := D.g_pos (D.h_pos hh) (D.order_pos hh hw)
  have hr := (div_le_iff₀ hg).mp (he N hw)
  simpa only [one_div, div_eq_mul_inv, mul_comm, one_mul] using hr

lemma eventually_bulk_compensator : UniformEventually
    (fun D => 512 * (D.ell : ℝ) * D.Q * D.kStar / D.dStar ^ 2 ≤ 1 / (2 ^ 15 : ℝ)) :=
  bound_bulk_compensator.le (by norm_num) (by positivity)

lemma eventually_gap_upper : UniformEventually (fun D => D.gamma ≤ D.d0 / 8192) := by
  filter_upwards [bound_gap_ratio.le (by norm_num) (by norm_num : (0 : ℝ) < 1 / 8192),
    eventually_ge_atTop (1 : ℝ)] with h he hh N hw
  let D := scaleData N h
  have hd := D.d0_pos (D.h_pos hh)
  have hr := (div_le_iff₀ hd).mp (he N hw)
  simpa only [one_div, div_eq_mul_inv, mul_comm, one_mul] using hr

end StarWindowCutoff
