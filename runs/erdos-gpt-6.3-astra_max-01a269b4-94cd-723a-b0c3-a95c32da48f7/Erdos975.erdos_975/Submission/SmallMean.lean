import Submission.RootLog
import Submission.ResidueCounts

/-!
# Small divisors of polynomial values

For a cutoff between `n / 2` and a fixed multiple of `n` the contribution is
asymptotically `c N log N`, where `c` is the mean number of roots.
-/

noncomputable section
open Filter Finset Polynomial Real
open scoped Topology

namespace Erdos975

def scale (N : ℕ) : ℝ := (N : ℝ) * log (N : ℝ)

lemma scale_nonneg (N : ℕ) : 0 ≤ scale N := by
  rcases eq_or_ne N 0 with rfl | hn
  · simp [scale]
  exact mul_nonneg (Nat.cast_nonneg _) (log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn))

lemma log_N_atTop : Tendsto (fun N : ℕ => log (N : ℝ)) atTop atTop :=
  tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

lemma scale_atTop : Tendsto scale atTop atTop :=
  tendsto_natCast_atTop_atTop.atTop_mul_atTop₀ log_N_atTop

lemma log_mul_ratio {r : ℕ} (hr : 0 < r) :
    Tendsto (fun N : ℕ => log (↑(r * N) : ℝ) / log (N : ℝ)) atTop (𝓝 1) := by
  have h := ((tendsto_const_nhds (x := log (r : ℝ))).div_atTop log_N_atTop).add
    (tendsto_const_nhds (x := (1 : ℝ)))
  rw [zero_add] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ), log_N_atTop.eventually_ne_atTop 0] with n hn hn'
  rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity), add_div, div_self hn']

variable {f : ℤ[X]} {c : ℝ} {r : ℕ}

private lemma roots_main (hm : Tendsto (avg (rhoFun f)) atTop (𝓝 c)) (hr : 0 < r) :
    Tendsto (fun N : ℕ => N * logRoots f (r * N) / scale N) atTop (𝓝 c) := by
  have hmul : Tendsto (fun N => r * N) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n hr) tendsto_id
  have h := ((tendsto_logRoots f hm).comp hmul).mul (log_mul_ratio hr)
  rw [mul_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ),
    (log_N_atTop.comp hmul).eventually_ne_atTop 0] with n hn h'
  dsimp only [Function.comp_apply] at h' ⊢
  rw [div_mul_div_cancel₀ h', scale, mul_div_mul_left _ _ (by positivity)]

private lemma roots_rem (hm : Tendsto (avg (rhoFun f)) atTop (𝓝 c)) (hr : 0 < r) :
    Tendsto (fun N : ℕ => totalRoots f (r * N) / scale N) atTop (𝓝 0) := by
  have hmul : Tendsto (fun N => r * N) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n hr) tendsto_id
  have h : Tendsto (fun n : ℕ => totalRoots f n / n) atTop (𝓝 c) := by
    simpa only [Function.comp_def, avg, Nat.floor_natCast, rhoFun_apply, totalRoots] using
      hm.comp tendsto_natCast_atTop_atTop
  refine (((h.comp hmul).mul_const (r : ℝ)).div_atTop log_N_atTop).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
  dsimp only [Function.comp_apply, scale]
  rw [Nat.cast_mul]
  field_simp

lemma smallDiv_mono {m u v : ℕ} (huv : u ≤ v) : smallDiv m u ≤ smallDiv m v :=
  card_le_card fun _ h => mem_filter.mpr ⟨(mem_filter.mp h).1, (mem_filter.mp h).2.trans huv⟩

lemma smallSum_mono {Y Z : ℕ → ℕ} (h : ∀ n : ℕ, Y n ≤ Z n) (N : ℕ) :
    smallSum f Y N ≤ smallSum f Z N :=
  sum_le_sum fun i _ => Nat.cast_le.mpr (smallDiv_mono (h i))

theorem tendsto_smallSum (hm : Tendsto (avg (rhoFun f)) atTop (𝓝 c))
    (hpos : ∀ᶠ n in atTop, 1 ≤ f.eval n) (Y : ℕ → ℕ)
    (hlo : ∀ n, n / 2 ≤ Y n) (hr : 0 < r) (hhi : ∀ n, Y n ≤ r * n) :
    Tendsto (fun N : ℕ => smallSum f Y N / scale N) atTop (𝓝 c) := by
  obtain ⟨C,hC⟩ := smallSum_lower f hpos
  have hl : Tendsto (fun N : ℕ => (N * logRoots f N - C * totalRoots f N) / scale N)
      atTop (𝓝 c) := by
    simpa only [one_mul, mul_zero, sub_zero, sub_div, mul_div_assoc] using
      (roots_main hm (by decide : 0 < 1)).sub ((roots_rem hm (by decide : 0 < 1)).const_mul C)
  have hu : Tendsto (fun N : ℕ => (N * logRoots f (r*N) + totalRoots f (r*N)) / scale N)
      atTop (𝓝 c) := by
    simpa only [add_zero, add_div] using (roots_main hm hr).add (roots_rem hm hr)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hl hu (fun n => ?_) (fun n => ?_)
  · exact div_le_div_of_nonneg_right ((hC n).trans (smallSum_mono hlo n)) (scale_nonneg n)
  · exact div_le_div_of_nonneg_right (smallSum_upper _ _ _ _ fun i hi =>
      (hhi i).trans (Nat.mul_le_mul_left _ hi)) (scale_nonneg n)

lemma half_mean (hm : Tendsto (avg (rhoFun f)) atTop (𝓝 c))
    (hpos : ∀ᶠ n in atTop, 1 ≤ f.eval n) :
    Tendsto (fun N => smallSum f (fun n => n / 2) N / scale N) atTop (𝓝 c) :=
  tendsto_smallSum hm hpos _ (fun _ => le_rfl) (by decide : 0 < 1) fun n => by
    simpa only [one_mul] using Nat.div_le_self n 2

lemma multiple_mean (hm : Tendsto (avg (rhoFun f)) atTop (𝓝 c))
    (hpos : ∀ᶠ n in atTop, 1 ≤ f.eval n) (hr : 0 < r) :
    Tendsto (fun N => smallSum f (fun n => r * n) N / scale N) atTop (𝓝 c) :=
  tendsto_smallSum hm hpos _
    (fun _ => (Nat.div_le_self _ _).trans (Nat.le_mul_of_pos_left _ hr)) hr (fun _ => le_rfl)

/-- Here the divisor cutoff is the summation limit itself. -/
lemma prefix_mean (hm : Tendsto (avg (rhoFun f)) atTop (𝓝 c))
    (hpos : ∀ᶠ n in atTop, 1 ≤ f.eval n) :
    Tendsto (fun N => smallSum f (fun _ => N) N / scale N) atTop (𝓝 c) := by
  have hu : Tendsto (fun N : ℕ => (N * logRoots f N + totalRoots f N) / scale N)
      atTop (𝓝 c) := by
    simpa only [one_mul, add_zero, add_div] using
      (roots_main hm (by decide : 0 < 1)).add (roots_rem hm (by decide : 0 < 1))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (half_mean hm hpos) hu (fun n => ?_)
    (fun n => div_le_div_of_nonneg_right (smallSum_upper _ _ _ _ fun _ _ => le_rfl) (scale_nonneg n))
  refine div_le_div_of_nonneg_right (sum_le_sum fun i hi => ?_) (scale_nonneg _)
  exact Nat.cast_le.mpr (smallDiv_mono ((Nat.div_le_self _ _).trans (mem_Iic.mp hi)))

end Erdos975
