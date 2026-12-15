import Submission.RootMean
import Submission.DivisorSums

/-!
# Logarithmically weighted root counts

Partial summation expresses `logRoots` in terms of the ordinary means. The
harmonic weights preserve their limit after normalization by `log N`.
-/

open Filter Real Polynomial Finset Asymptotics
open scoped Topology

namespace Erdos975

private lemma logRoots_eq (f : ℤ[X]) (N : ℕ) :
    logRoots f N = totalRoots f N / N +
      ∑ n ∈ range N, totalRoots f n / n * ((n : ℝ) + 1)⁻¹ := by
  unfold logRoots totalRoots
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_Icc_succ_top (Nat.succ_pos N), sum_Icc_succ_top (Nat.succ_pos N),
      ih, sum_range_succ, Nat.cast_succ]
    by_cases hN : N = 0
    · subst N; simp
    have h : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
    field_simp
    ring

private lemma log_nat_atTop : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

private lemma tendsto_harmonic_mean {a : ℕ → ℝ} {c : ℝ} (ha : Tendsto a atTop (𝓝 c)) :
    Tendsto (fun N => (∑ n ∈ range N, a n * ((n : ℝ) + 1)⁻¹) / Real.log (N : ℝ))
      atTop (𝓝 c) := by
  let w (n : ℕ) := ((n : ℝ) + 1)⁻¹
  have hdiff : Tendsto (fun N => (∑ n ∈ range N, w n) - Real.log (N : ℝ)) atTop
      (𝓝 eulerMascheroniConstant) := by
    simpa [harmonic, Rat.cast_sum, w] using Real.tendsto_harmonic_sub_log
  have hw : Tendsto (fun N => ∑ n ∈ range N, w n) atTop atTop := by
    simpa only [sub_add_cancel] using hdiff.add_atTop log_nat_atTop
  have hratio : Tendsto (fun N => (∑ n ∈ range N, w n) / Real.log (N : ℝ)) atTop (𝓝 1) := by
    rw [← tendsto_sub_nhds_zero_iff]
    refine (hdiff.div_atTop log_nat_atTop).congr' ?_
    filter_upwards [log_nat_atTop.eventually_ne_atTop 0] with N hN
    rw [sub_div, div_self hN]
  -- Sum the errors relative to the divergent series of weights.
  have herr : (fun n => (a n - c) * w n) =o[atTop] w := by
    simpa only [one_mul] using ((isLittleO_one_iff ℝ).2
      (tendsto_sub_nhds_zero_iff.2 ha)).mul_isBigO (isBigO_refl w atTop)
  have hsum := herr.sum_range (fun n => by change 0 ≤ ((n : ℝ) + 1)⁻¹; positivity) hw
  have hbound : (fun N => ∑ n ∈ range N, w n) =O[atTop] fun N => Real.log (N : ℝ) :=
    (isEquivalent_of_tendsto_one hratio).isBigO
  have hzero := (hsum.trans_isBigO hbound).tendsto_div_nhds_zero
  simpa only [sub_mul, sum_sub_distrib, ← mul_sum, sub_div, mul_div_assoc, sub_add_cancel,
    mul_one, zero_add, w] using hzero.add (hratio.const_mul c)

/-- The logarithmic root count has the same limiting mean as the ordinary count. -/
theorem tendsto_logRoots (f : ℤ[X]) {c : ℝ} (hm : Tendsto (avg (rhoFun f)) atTop (𝓝 c)) :
    Tendsto (fun N : ℕ => logRoots f N / Real.log (N : ℝ)) atTop (𝓝 c) := by
  have ha : Tendsto (fun n : ℕ => totalRoots f n / n) atTop (𝓝 c) := by
    simpa only [Function.comp_def, avg, Nat.floor_natCast, rhoFun_apply, totalRoots] using
      hm.comp tendsto_natCast_atTop_atTop
  simpa only [logRoots_eq, add_div, zero_add] using
    (ha.div_atTop log_nat_atTop).add (tendsto_harmonic_mean ha)

end Erdos975
