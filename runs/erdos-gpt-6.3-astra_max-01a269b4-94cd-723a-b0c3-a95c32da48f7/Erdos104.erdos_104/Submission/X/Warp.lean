import Submission.X.Base

noncomputable section
namespace Erdos104.Flex
open Filter Topology

private def slope (x y : ℝ) : ℝ :=
  1 + 3/4 * (x+y) + 3/4 * (x^2 + x*y + y^2)

private lemma warp_factor (x : ℝ) : warp x = x * slope x 0 := by
  unfold warp slope
  ring

private lemma slope_lower (x : ℝ) : 1/2 ≤ slope x 0 := by
  unfold slope
  nlinarith [sq_nonneg (x + 1/2)]

lemma warp_undo (x : ℝ) : warp (undo x) = x := by
  apply Function.invFun_eq
  let r := 2 * |x|
  have hr : 0 ≤ r := by unfold r; positivity
  have hlo : warp (-r) ≤ x := by
    rw [warp_factor]
    apply (mul_le_mul_of_nonpos_left (slope_lower (-r)) (neg_nonpos.mpr hr)).trans
    unfold r
    linarith [neg_abs_le x]
  have hhi : x ≤ warp r := by
    rw [warp_factor]
    apply le_trans _ (mul_le_mul_of_nonneg_left (slope_lower r) hr)
    unfold r
    linarith [le_abs_self x]
  obtain ⟨u, _, hu⟩ := intermediate_value_Icc (neg_le_self hr) warp_cont.continuousOn
    (show x ∈ Set.Icc (warp (-r)) (warp r) from ⟨hlo, hhi⟩)
  exact ⟨u, hu⟩

lemma undo_zero {s : Filter ℕ} {x : ℕ → ℝ} (hx : Tendsto x s (𝓝 0)) :
    Tendsto (fun i => undo (x i)) s (𝓝 0) := by
  have hb (u : ℝ) : |undo u| ≤ 2 * |u| := by
    have h := mul_le_mul_of_nonneg_left ((slope_lower (undo u)).trans (le_abs_self _))
      (abs_nonneg (undo u))
    rw [← abs_mul, ← warp_factor, warp_undo] at h
    linarith
  have ht : Tendsto (fun i => 2 * |x i|) s (𝓝 0) := by
    simpa using hx.abs.const_mul 2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using ht.neg) ht
    (fun i => (abs_le.mp (hb (x i))).1) (fun i => (abs_le.mp (hb (x i))).2)

private lemma slope_limit {s : Filter ℕ} {x y : ℕ → ℝ} (hx : Tendsto x s (𝓝 0))
    (hy : Tendsto y s (𝓝 0)) : Tendsto (fun i => slope (x i) (y i)) s (𝓝 1) := by
  have hc : Continuous (fun p : ℝ × ℝ => slope p.1 p.2) := by unfold slope; fun_prop
  simpa [Function.comp_def, slope] using (hc.tendsto (0, 0)).comp (hx.prodMk_nhds hy)

private lemma warp_quot (x y d : ℝ) :
    (warp x - warp y)/d = (x-y)/d * slope x y := by
  unfold warp slope
  ring

lemma warp_diff {s : Filter ℕ} {x y d : ℕ → ℝ} {v : ℝ} (hx : Tendsto x s (𝓝 0))
    (hy : Tendsto y s (𝓝 0)) (he : Tendsto (fun i => (warp (x i)-warp (y i))/d i) s (𝓝 v)) :
    Tendsto (fun i => (x i-y i)/d i) s (𝓝 v) := by
  have hs := slope_limit hx hy
  have ht := he.div hs one_ne_zero
  rw [div_one] at ht
  refine ht.congr' ?_
  filter_upwards [hs.eventually_ne one_ne_zero] with i hi
  simp only [Pi.div_apply, warp_quot, mul_div_cancel_right₀ _ hi]

lemma warp_sub {s : Filter ℕ} {x y d : ℕ → ℝ} {v : ℝ} (hx : Tendsto x s (𝓝 0))
    (hy : Tendsto y s (𝓝 0)) (he : Tendsto (fun i => (x i-y i)/d i) s (𝓝 v)) :
    Tendsto (fun i => (warp (x i)-warp (y i))/d i) s (𝓝 v) := by
  simpa only [warp_quot, mul_one] using he.mul (slope_limit hx hy)

lemma undo_limit {s : Filter ℕ} {x y : ℕ → ℝ} {v : ℝ} (hx : Tendsto x s (𝓝 0))
    (hy : Tendsto (fun i => x i/y i) s (𝓝 v)) :
    Tendsto (fun i => undo (x i)/y i) s (𝓝 v) := by
  simpa only [sub_zero] using warp_diff (d := y) (v := v) (undo_zero hx)
    (y := fun _ => 0) tendsto_const_nhds (by simpa only [warp_undo, warp_zero, sub_zero] using hy)

lemma warp_limit {s : Filter ℕ} {x y : ℕ → ℝ} {v : ℝ} (hx : Tendsto x s (𝓝 0))
    (hy : Tendsto (fun i => x i/y i) s (𝓝 v)) :
    Tendsto (fun i => warp (x i)/y i) s (𝓝 v) := by
  simpa only [warp_zero, sub_zero] using warp_sub (d := y) (v := v) hx
    (y := fun _ => 0) tendsto_const_nhds (by simpa only [sub_zero] using hy)

end Erdos104.Flex
