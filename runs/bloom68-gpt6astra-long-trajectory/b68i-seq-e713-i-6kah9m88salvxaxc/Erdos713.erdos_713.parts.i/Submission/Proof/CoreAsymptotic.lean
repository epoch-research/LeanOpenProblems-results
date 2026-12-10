import Submission.Proof.CoreGuard
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! The derived g(n,R) tends to zero for every divergent R(n). This is
additional to, not a replacement for, the finite guarded endpoint. -/
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
namespace SquareCore
open Finset Filter
open scoped Classical Topology
attribute [local instance] Classical.propDecidable
noncomputable section

theorem dyadicCount_zero {R H : ℝ} (hR : 0 < R) (hHR : H ≤ R) : dyadicCount R H = 0 := by
  unfold dyadicCount
  rw [dif_pos hR,Nat.find_eq_zero]
  simpa [dyadic] using hHR

theorem dyadicCount_log_bound {R H : ℝ} (hR : 1 ≤ R) (hRH : R < H) :
    (dyadicCount R H : ℝ) ≤ 1 + Real.log H / Real.log 2 := by
  have hRp : 0 < R := lt_of_lt_of_le (by norm_num) hR
  have hHp : 0 < H := hRp.trans hRH
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have htop := dyadicCount_top hRp hRH
  have hpow : (2:ℝ)^(dyadicCount R H) ≤ 2*H := by
    unfold dyadic at htop
    have hmul := mul_le_mul_of_nonneg_left hR (pow_nonneg (by norm_num : (0:ℝ) ≤ 2) (dyadicCount R H))
    linarith
  have hh := Real.log_le_log (pow_pos (by norm_num : (0:ℝ) < 2) _) hpow
  rw [Real.log_pow, Real.log_mul (by norm_num) hHp.ne'] at hh
  have hdiv := (le_div_iff₀ hlog2).mpr hh
  have he : (Real.log 2 + Real.log H)/Real.log 2 = 1 + Real.log H/Real.log 2 := by
    rw [add_div,div_self hlog2.ne']
  rwa [he] at hdiv

theorem high_le_order {n : ℕ} (hn : 1 ≤ n) : high n ≤ (n:ℝ) := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h := Real.rpow_le_rpow_of_exponent_le hn' (by norm_num [xi] : (1/2-xi) ≤ (1:ℝ))
  simpa only [high,Real.rpow_one] using h

theorem dyadicCount_log_order {n : ℕ} (hn : 1 ≤ n) {R : ℝ} (hR : 1 ≤ R) :
    (dyadicCount R (high n) : ℝ) ≤ 1 + Real.log (n:ℝ)/Real.log 2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hnpos : 0 < n := by omega
  by_cases hRH : R < high n
  · have h := dyadicCount_log_bound hR hRH
    have hl := Real.log_le_log (high_pos hnpos) (high_le_order hn)
    have hd := div_le_div_of_nonneg_right hl hlog2.le
    linarith
  · rw [dyadicCount_zero (lt_of_lt_of_le (by norm_num) hR) (le_of_not_gt hRH)]
    have hln := Real.log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast hn)
    have hdiv := div_nonneg hln hlog2.le
    norm_num
    linarith

theorem bin_count_decay (R : ℕ → ℝ) (hR : Tendsto R atTop atTop) :
    Tendsto (fun n => (dyadicCount (R n) (high n) : ℝ) * (n:ℝ)^(-(1/8:ℝ))) atTop (𝓝 0) := by
  have hn : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hp := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/8)).comp hn
  have hlog := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/8)).tendsto_div_nhds_zero.comp hn
  have hsum : Tendsto (fun n : ℕ => (n:ℝ)^(-(1/8:ℝ)) +
      (Real.log (n:ℝ)/(n:ℝ)^(1/8:ℝ))/Real.log 2) atTop (𝓝 0) := by
    simpa only [zero_div,add_zero,Function.comp_def] using hp.add (hlog.div_const (Real.log 2))
  have hup : Tendsto (fun n : ℕ => (1+Real.log (n:ℝ)/Real.log 2)*(n:ℝ)^(-(1/8:ℝ))) atTop (𝓝 0) := by
    apply hsum.congr'
    exact Eventually.of_forall (fun n => by dsimp only; rw [Real.rpow_neg (Nat.cast_nonneg n)]; ring)
  apply squeeze_zero' _ _ hup
  · exact Eventually.of_forall (fun n => mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  · filter_upwards [hR.eventually (eventually_ge_atTop 1), eventually_ge_atTop (1:ℕ)] with n hRn hn
    exact mul_le_mul_of_nonneg_right (dyadicCount_log_order hn hRn) (Real.rpow_nonneg (Nat.cast_nonneg n) _)

theorem delta_tendsto (R : ℕ → ℝ) (hR : Tendsto R atTop atTop) :
    Tendsto (fun n => delta (R n)) atTop (𝓝 1) := by
  have hi : Tendsto (fun n => (R n)⁻¹) atTop (𝓝 0) := hR.inv_tendsto_atTop
  have h1 : Tendsto (fun _n : ℕ => (1:ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have h := h1.sub (hi.const_mul 10)
  simpa only [delta,div_eq_mul_inv,mul_zero,sub_zero] using h

/-- No assumed bin-loss oracle and no imposed rate of divergence of R. -/
theorem geometricGuard_tendsto_zero (D k σ : ℝ) (f : ℕ)
    (R : ℕ → ℝ) (hR : Tendsto R atTop atTop) :
    Tendsto (fun n => geometricGuard n D k σ (R n) f) atTop (𝓝 0) := by
  have hn : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hd := delta_tendsto R hR
  have hd6 : Tendsto (fun n => (delta (R n))^(-(2/3:ℝ))) atTop (𝓝 1) := by
    simpa only [Real.one_rpow] using hd.rpow_const (p := -(2/3:ℝ)) (Or.inl one_ne_zero)
  have hd8 : Tendsto (fun n => (delta (R n))^(-(1/2:ℝ))) atTop (𝓝 1) := by
    simpa only [Real.one_rpow] using hd.rpow_const (p := -(1/2:ℝ)) (Or.inl one_ne_zero)
  have hc6 : Tendsto (fun n => A6 D k (R n)) atTop
      (𝓝 ((2*k)^(1/3:ℝ)*D^(4/3:ℝ)*(10:ℝ)^(1/3:ℝ)/(1-(2:ℝ)^(-(1/3:ℝ))))) := by
    simpa only [A6,coefficient6,mul_one] using
      ((hd6.const_mul ((2*k)^(1/3:ℝ)*D^(4/3:ℝ))).mul_const ((10:ℝ)^(1/3:ℝ))).div_const (1-(2:ℝ)^(-(1/3:ℝ)))
  have hc8 : Tendsto (fun n => A8 D k (R n)) atTop
      (𝓝 ((2*k)^(1/2:ℝ)*D^(5/4:ℝ)*(10:ℝ)^(1/4:ℝ))) := by
    simpa only [A8,coefficient8,mul_one] using
      ((hd8.const_mul ((2*k)^(1/2:ℝ)*D^(5/4:ℝ))).mul_const ((10:ℝ)^(1/4:ℝ)))
  have ht1 : Tendsto (fun n => A6 D k (R n) * (R n)^(-(1/3:ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero,Function.comp_def] using hc6.mul ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/3)).comp hR)
  have ht2 : Tendsto (fun n => A8 D k (R n) * (dyadicCount (R n) (high n):ℝ) * (n:ℝ)^(-(1/8:ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero,mul_assoc] using hc8.mul (bin_count_decay R hR)
  have ht3 : Tendsto (fun n : ℕ => 8*k*D*(n:ℝ)^(-xi)) atTop (𝓝 0) := by
    simpa only [mul_zero,Function.comp_def] using ((tendsto_rpow_neg_atTop (by norm_num [xi] : 0<xi)).comp hn).const_mul (8*k*D)
  have ht4 : Tendsto (fun n => 4*D*10/(delta (R n)*R n)) atTop (𝓝 0) := by
    have hh := ((hd.inv₀ one_ne_zero).mul hR.inv_tendsto_atTop).const_mul (4*D*10)
    simpa [div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm] using hh
  have ht := (((ht1.add ht2).add ht3).add ht4).const_mul (256*Sampling.Q f/σ)
  simpa only [geometricGuard,geometricG,add_zero,mul_zero] using ht

end
end SquareCore
