import Submission.ChartLimit

/-! # Passing between large targets and finite stage windows

Chart stages partition the positive integers, and `scale k = log (place k)` grows
at least linearly. These facts give uniform estimates on each stage without
choosing or enumerating the maximizing target. -/

namespace Erdos66.Roll.Chart

open Filter Finset MeasureTheory
open scoped Topology

variable (c : Roll.Chart)

theorem stage_eq_of_mem_window {k n : ℕ} (hn : n ∈ c.window k) : c.stage n = k :=
  (c.stage_eq_iff ((c.place_pos k).trans_le (mem_Ico.mp hn).1)).mpr (mem_Ico.mp hn)

/-- An eventual bound on all targets is uniform over the targets in each sufficiently late stage. -/
theorem eventually_window_iff {P : ℕ → ℕ → Prop} :
    (∀ᶠ k in atTop, ∀ n ∈ c.window k, P k n) ↔ ∀ᶠ n in atTop, P (c.stage n) n := by
  constructor
  · intro h
    filter_upwards [c.tendsto_stage.eventually h, eventually_gt_atTop 0] with n hn hpos
    exact hn n (c.mem_stage hpos)
  · intro h
    obtain ⟨N, hN⟩ := eventually_atTop.mp h
    filter_upwards [eventually_ge_atTop N] with k hk n hn
    have hp := hN n (hk.trans ((c.strictMono_place.id_le k).trans (mem_Ico.mp hn).1))
    rwa [c.stage_eq_of_mem_window hn] at hp

theorem two_pow_le_place (k : ℕ) : 2^k ≤ c.place k := by
  induction k with
  | zero => simp
  | succ k h => simpa only [pow_succ,place_succ] using Nat.mul_le_mul h (c.slot k).hr

theorem linear_le_scale (k : ℕ) : (k:ℝ) * Real.log 2 ≤ c.scale k := by
  have hp := c.two_pow_le_place k
  have h : (2^k:ℝ) ≤ c.place k := by exact_mod_cast hp
  simpa [Real.log_pow,scale] using Real.log_le_log (by positivity) h

theorem scale_pos_of_pos {k : ℕ} (hk : 0 < k) : 0 < c.scale k :=
  (mul_pos (Nat.cast_pos.mpr hk) (Real.log_pos (by norm_num : (1:ℝ)<2))).trans_le (c.linear_le_scale _)

theorem log_le_scale_succ {n k : ℕ} (hn : n ∈ c.window k) : Real.log n ≤ c.scale (k+1) := by
  have h := mem_Ico.mp hn
  exact Real.log_le_log (Nat.cast_pos.mpr ((c.place_pos k).trans_le h.1)) (Nat.cast_le.mpr h.2.le)

/-- The logarithmic size of any representative agrees with its stage scale asymptotically. -/
theorem tendsto_log_div_stageScale
    (hs : Tendsto (fun k => c.scale (k+1) / c.scale k) atTop (𝓝 1)) :
    Tendsto (fun n : ℕ => Real.log n / c.scale (c.stage n)) atTop (𝓝 1) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hs.comp c.tendsto_stage)
  · filter_upwards [eventually_gt_atTop 0,c.tendsto_stage.eventually_gt_atTop 0] with n hp hk
    exact (one_le_div (c.scale_pos_of_pos hk)).mpr (c.scale_le (c.mem_stage hp))
  · filter_upwards [eventually_gt_atTop 0] with n hp
    exact div_le_div_of_nonneg_right (c.log_le_scale_succ (c.mem_stage hp)) (c.scale_nonneg _)

/-- Replace `log n` by `scale (stage n)` in an analytic asymptotic; `f` may already include
an arbitrary stage-specific factor, e.g. the exponential tilt of the marked-row sum. -/
theorem tendsto_div_stageScale {f : ℕ → ℝ} {d : ℝ}
    (hs : Tendsto (fun k => c.scale (k+1) / c.scale k) atTop (𝓝 1))
    (hf : Tendsto (fun n : ℕ => f n / Real.log n) atTop (𝓝 d)) :
    Tendsto (fun n => f n / c.scale (c.stage n)) atTop (𝓝 d) := by
  have h := hf.mul (c.tendsto_log_div_stageScale hs)
  rw [mul_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (1:ℕ)] with n hn
  field_simp [ne_of_gt (Real.log_pos (Nat.one_lt_cast.mpr hn))]

theorem eventually_uniform_lt_scale {f : ℕ → ℝ} {d C : ℝ}
    (hs : Tendsto (fun k => c.scale (k+1) / c.scale k) atTop (𝓝 1))
    (hf : Tendsto (fun n : ℕ => f n / Real.log n) atTop (𝓝 d)) (hd : d < C) :
    ∀ᶠ k in atTop, ∀ n ∈ c.window k, f n < C * c.scale k := by
  apply c.eventually_window_iff.mpr
  filter_upwards [(c.tendsto_div_stageScale hs hf).eventually_lt_const hd,
    c.tendsto_stage.eventually_gt_atTop 0] with n h hk
  exact (div_lt_iff₀ (c.scale_pos_of_pos hk)).mp h

theorem eventually_uniform_abs_sub_lt_scale {f : ℕ → ℝ} {d η : ℝ}
    (hs : Tendsto (fun k => c.scale (k+1) / c.scale k) atTop (𝓝 1))
    (hf : Tendsto (fun n : ℕ => f n / Real.log n) atTop (𝓝 d)) (hη : 0 < η) :
    ∀ᶠ k in atTop, ∀ n ∈ c.window k, |f n - d * c.scale k| < η * c.scale k := by
  apply c.eventually_window_iff.mpr
  have h := Metric.tendsto_nhds.mp (c.tendsto_div_stageScale hs hf) η hη
  filter_upwards [h,c.tendsto_stage.eventually_gt_atTop 0] with n hn hk
  have hpos := c.scale_pos_of_pos hk
  rw [Real.dist_eq] at hn
  have heq : f n / c.scale (c.stage n) - d = (f n - d * c.scale (c.stage n)) / c.scale (c.stage n) := by field_simp
  rwa [heq, abs_div, abs_of_pos hpos, div_lt_iff₀ hpos] at hn

theorem eventually_scale_succ_le {A : ℝ} (hA : 1 < A)
    (hs : Tendsto (fun k => c.scale (k+1) / c.scale k) atTop (𝓝 1)) :
    ∀ᶠ k in atTop, c.scale (k+1) ≤ A * c.scale k := by
  filter_upwards [hs.eventually_lt_const hA,eventually_gt_atTop 0] with k hk hp
  exact ((div_lt_iff₀ (c.scale_pos_of_pos hp)).mp hk).le

/-- Exponential decay on the stage log scale is summable already for the smallest allowed radices. -/
theorem summable_exp_neg_scale {δ : ℝ} (hδ : 0 < δ) : Summable (fun k => Real.exp (-δ * c.scale k)) := by
  have h := Real.summable_exp_nat_mul_iff.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hδ)
    (Real.log_pos (by norm_num : (1:ℝ)<2)))
  refine h.of_nonneg_of_le (fun k => (Real.exp_pos _).le) ?_
  intro k
  apply Real.exp_le_exp.mpr
  have hl := mul_le_mul_of_nonpos_left (c.linear_le_scale k) (neg_nonpos.mpr hδ.le)
  linarith only [hl]

/-- Union over all physical targets of a stage.  Unlike near rows no compression is needed
when the pointwise tail exponent exceeds the upper-end log scale. -/
theorem summable_window_events {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (E : ℕ → ℕ → Set Ω) {a b F : ℝ} (hab : a < b) (hF : 0 ≤ F)
    (hs : ∀ᶠ k in atTop, c.scale (k+1) ≤ a*c.scale k)
    (he : ∀ᶠ k in atTop, ∀ n ∈ c.window k, μ.real (E k n) ≤ F * Real.exp (-b * c.scale k)) :
    Summable (fun k => μ.real (⋃ n ∈ c.window k, E k n)) := by
  apply ((c.summable_exp_neg_scale (sub_pos.mpr hab)).mul_left F).of_norm_bounded_eventually
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [hs,he] with k hk h
  rw [Real.norm_of_nonneg measureReal_nonneg]
  have hs' : ((c.window k).card : ℝ) ≤ Real.exp (a * c.scale k) := calc
    _ ≤ (c.place (k+1):ℝ) := by exact_mod_cast (show (c.window k).card ≤ c.place (k+1) by simp [window])
    _ = Real.exp (c.scale (k+1)) := (Real.exp_log (Nat.cast_pos.mpr (c.place_pos _))).symm
    _ ≤ _ := Real.exp_le_exp.mpr hk
  calc
    _ ≤ ∑ n ∈ c.window k, μ.real (E k n) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _n ∈ c.window k, F * Real.exp (-b * c.scale k) := sum_le_sum h
    _ = (c.window k).card * (F * Real.exp (-b * c.scale k)) := by simp
    _ ≤ Real.exp (a*c.scale k) * (F * Real.exp (-b * c.scale k)) := by gcongr
    _ = _ := by rw [mul_left_comm,← Real.exp_add]; congr 2; ring

/-- Direct far-event handoff for the canonical independent key law. -/
theorem summable_far_of_exp_tail (q : Key → unitInterval) (η : ℝ)
    (hs : ∀ᶠ k in atTop, c.scale (k+1) ≤ 2*c.scale k)
    (he : ∀ᶠ k in atTop, ∀ n ∈ c.window k,
      (maskLaw q).real (c.farBad η k n) ≤ Real.exp (-7*c.scale k)) :
    Summable (fun k => (maskLaw q).real (⋃ n ∈ c.window k, c.farBad η k n)) := by
  exact c.summable_window_events (maskLaw q) (c.farBad η) (a:=2) (b:=7) (F:=1) (by norm_num) zero_le_one hs
    (by simpa only [one_mul] using he)

end Erdos66.Roll.Chart
