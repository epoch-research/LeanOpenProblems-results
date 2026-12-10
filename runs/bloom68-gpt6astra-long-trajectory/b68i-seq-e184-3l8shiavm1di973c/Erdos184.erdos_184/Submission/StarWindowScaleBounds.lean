import Submission.StarWindowScaleAnalysis
import Submission.StarWindowScaleElementary

/-!
# Derived uniform bounds for every retuned scale

All bounds are proved from `h+1 ≤ N ≤ h^(1001/1000)`. Natural ceilings retain
additive slack. The exact retuned gap gives exponent `-969/1000` for `1/g`;
the length bound has exponent `4/125`, not the obsolete `53/250`.
-/

set_option linter.unusedSectionVars false
set_option maxHeartbeats 0
open Filter Asymptotics Topology
noncomputable section
namespace StarWindowCutoff
open ScaleData

lemma bound_N : UniformBound (fun D => (D.N : ℝ)) (1001 / 1000) 0 := by
  refine ⟨1, by norm_num, ?_⟩
  exact Filter.Eventually.of_forall (fun h N hN => by
    change |(N : ℝ)| ≤ 1 * monomial (1001 / 1000) 0 h
    simpa only [monomial, pow_zero, one_mul, abs_of_nonneg (Nat.cast_nonneg N : (0 : ℝ) ≤ N)] using hN.2)

lemma bound_inv_rpow (a : ℝ) : UniformBound (fun D => 1 / D.h ^ a) (-a) 0 := by
  apply (UniformBound.rpow (-a)).congr_eventually
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with h hh N hN
  change h ^ (-a) = 1 / h ^ a
  rw [Real.rpow_neg (by linarith : 0 ≤ h), one_div]

lemma bound_inv_h : UniformBound (fun D => 1 / D.h) (-1) 0 := by
  simpa only [Real.rpow_one] using bound_inv_rpow 1

lemma bound_inv_N : UniformBound (fun D => 1 / (D.N : ℝ)) (-1) 0 := by
  apply bound_inv_h.mono
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with h hh N hw
  have h0 : 0 < h := by linarith
  have hNh : h ≤ (N : ℝ) := by linarith [hw.1]
  change |1 / (N : ℝ)| ≤ |1 / h|
  rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
  exact one_div_le_one_div_of_le h0 hNh

lemma bound_d0 : UniformBound ScaleData.d0 (199 / 200) 0 := UniformBound.rpow _
lemma bound_t : UniformBound ScaleData.t (399 / 400) 0 := UniformBound.rpow _
lemma bound_q0 : UniformBound ScaleData.q0 (799 / 800) 0 := UniformBound.rpow _

lemma bound_inv_d0 : UniformBound (fun D => 1 / D.d0) (-199 / 200) 0 := by
  simpa [d0, StarWindow.coreScale, neg_div] using bound_inv_rpow (199 / 200)

lemma bound_inv_dStar : UniformBound (fun D => 1 / D.dStar) (-199 / 200) 0 := by
  apply (bound_inv_d0.smul 2).congr
  intro D
  unfold dStar
  ring

lemma bound_q : UniformBound (fun D => (D.q : ℝ)) (799 / 800) 0 :=
  bound_q0.ceil (by norm_num)

lemma bound_inv_q : UniformBound (fun D => 1 / (D.q : ℝ)) (-799 / 800) 0 := by
  have hq0 : UniformBound (fun D => 1 / D.q0) (-799 / 800) 0 := by
    simpa [q0, StarWindow.exceptionScale, neg_div] using bound_inv_rpow (799 / 800)
  apply hq0.mono
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with h hh N hw
  let D := scaleData N h
  have h0 : 0 < D.h := by change 0 < h; linarith
  have hq0 := D.q0_pos h0
  change |1 / (D.q : ℝ)| ≤ |1 / D.q0|
  rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
  exact one_div_le_one_div_of_le hq0 D.q0_le_q

lemma bound_Q : UniformBound (fun D => (D.Q : ℝ)) (1001 / 1000) 0 := by
  apply ((bound_N.smul 16).add (bound_q.weaken (by norm_num) le_rfl)).congr
  intro D
  simp only [Q, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]

lemma bound_Q_add_one : UniformBound (fun D => (D.Q : ℝ) + 1) (1001 / 1000) 0 :=
  bound_Q.add ((UniformBound.const 1).weaken (by norm_num) le_rfl)

lemma eventually_N_one : UniformEventually (fun D => 1 ≤ (D.N : ℝ)) := by
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with h hh N hw
  exact (scaleData N h).order_ge_one hh hw

lemma bound_log_N : UniformBound (fun D => Real.log (D.N : ℝ)) 0 1 :=
  bound_N.log_of_one_le eventually_N_one

lemma bound_F : UniformBound ScaleData.F 0 1 := by
  have hc := (bound_log_N.div_const (Real.log 2)).ceil (by norm_num)
  apply (((UniformBound.const 1).weaken le_rfl (by omega)).add hc).congr
  intro D
  rfl

lemma bound_inv_F : UniformBound (fun D => 1 / D.F) 0 0 := by
  apply (UniformBound.const 1).mono
  exact Filter.Eventually.of_forall (fun h N hw => by
    let D := scaleData N h
    have hF := D.F_pos
    change |1 / D.F| ≤ |(1 : ℝ)|
    rw [abs_of_nonneg (by positivity), abs_one]
    simpa using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) D.F_ge_one)

/-- The upper gap bound uses the lower order bound, not `N=h`. -/
lemma bound_gamma : UniformBound ScaleData.gamma (97 / 100) 0 := by
  have hb : UniformBound
      (fun D => D.h ^ (197 / 100 : ℝ) * (1 / D.F) ^ 2 * (1 / (D.N : ℝ)) / 8192)
      (97 / 100) 0 := by
    convert (((UniformBound.rpow (197 / 100)).mul (bound_inv_F.pow 2)).mul bound_inv_N).div_const 8192
      using 1; norm_num
  apply hb.congr_eventually
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with h hh N hw
  let D := scaleData N h
  have he := D.gamma_eq (by change 0 < h; linarith)
  change D.h ^ (197 / 100 : ℝ) * (1 / D.F) ^ 2 * (1 / (D.N : ℝ)) / 8192 = D.gamma
  rw [he]
  ring

/-- Exact retuned lower-gap reciprocal, uniform in the entire order window. -/
lemma bound_inv_g : UniformBound (fun D => 1 / D.g) (-969 / 1000) 2 := by
  have hb : UniformBound
      (fun D => 32768 * D.F ^ 2 * (D.N : ℝ) * D.h ^ (-197 / 100 : ℝ))
      (-969 / 1000) 2 := by
    convert (((bound_F.pow 2).smul 32768).mul bound_N).mul (UniformBound.rpow (-197 / 100))
      using 1; norm_num
  apply hb.congr_eventually
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with h hh N hw
  exact ((scaleData N h).inv_g_eq (by change 0 < h; linarith)).symm

lemma bound_Rsm : UniformBound ScaleData.Rsm (-969 / 1000) 2 := by
  apply (bound_inv_g.add ((bound_inv_d0.smul 8).weaken (by norm_num) (by omega))).congr
  intro D
  unfold Rsm
  ring

lemma bound_scalar_argument :
    UniformBound (fun D => 64 * (D.N : ℝ) * ((D.Q : ℝ) + 1)) (1001 / 500) 0 := by
  convert (bound_N.smul 64).mul bound_Q_add_one using 1; norm_num

lemma bound_s : UniformBound ScaleData.s 0 1 := by
  have hone : UniformEventually (fun D => 1 ≤ 64 * (D.N : ℝ) * ((D.Q : ℝ) + 1)) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with h hh N hw
    exact ((scaleData N h).scalar_argument_gt_one hh hw).le
  exact (bound_scalar_argument.log_of_one_le hone).smul 100

lemma bound_log_reservoir : UniformBound (fun D => Real.log (8192 * (D.N : ℝ))) 0 1 := by
  apply (bound_N.smul 8192).log_of_one_le
  filter_upwards [eventually_N_one] with h hh N hw
  have hN := hh N hw
  change 1 ≤ 8192 * (N : ℝ)
  change 1 ≤ (N : ℝ) at hN
  linarith

lemma bound_mix_log :
    UniformBound (fun D => Real.log (64 * (D.N : ℝ) ^ 2 / D.dStar)) 0 1 := by
  have hb : UniformBound (fun D => 64 * (D.N : ℝ) ^ 2 / D.dStar) (1007 / 1000) 0 := by
    have hp := ((bound_N.pow 2).smul 64).mul bound_inv_dStar
    convert hp using 1 <;> norm_num [div_eq_mul_inv]
  apply hb.log_of_one_le
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with h hh N hw
  exact ((scaleData N h).mix_log_argument_gt_one hh hw).le

lemma bound_Bret : UniformBound ScaleData.Bret (399 / 400) 1 := by
  have hfirst := (bound_t.smul (16 * p)).weaken le_rfl (by omega : 0 ≤ 1)
  have hsecond : UniformBound (fun D => D.t / 4 * D.s) (399 / 400) 1 := by
    simpa only [add_zero, zero_add] using (bound_t.div_const 4).mul bound_s
  have hthird := bound_s.weaken (by norm_num : (0 : ℝ) ≤ 399 / 400) le_rfl
  exact (hfirst.add hsecond).add hthird

lemma bound_kStar : UniformBound (fun D => (D.kStar : ℝ)) (3 / 500) 0 := by
  have hb : UniformBound (fun D => 64 * (D.N : ℝ) / D.d0) (3 / 500) 0 := by
    have hp := (bound_N.smul 64).mul bound_inv_d0
    convert hp using 1 <;> norm_num [div_eq_mul_inv]
  exact hb.ceil (by norm_num)

lemma bound_mixArgument : UniformBound ScaleData.mixArgument (4 / 125) 3 := by
  have hp := (((bound_N.smul (2 ^ 16)).mul bound_inv_g).mul bound_mix_log)
  convert hp.congr (g := ScaleData.mixArgument) (fun D => by unfold mixArgument; ring) using 1; norm_num

/-- This bound includes the additive ceiling slack AND the final `+1`. -/
lemma bound_ell : UniformBound (fun D => (D.ell : ℝ)) (4 / 125) 3 := by
  have hp := ((bound_mixArgument.ceil (by norm_num)).smul 2).add
    ((UniformBound.const 1).weaken (by norm_num) (by omega))
  apply hp.congr
  intro D
  simp only [ell, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]

lemma bound_ell_add_one : UniformBound (fun D => (D.ell : ℝ) + 1) (4 / 125) 3 :=
  bound_ell.add ((UniformBound.const 1).weaken (by norm_num) (by omega))

end StarWindowCutoff
