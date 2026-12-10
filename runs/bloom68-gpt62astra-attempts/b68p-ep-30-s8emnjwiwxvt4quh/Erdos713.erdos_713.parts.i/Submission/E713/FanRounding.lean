import Submission.E713.FanRectangles
import Submission.E713.FanLimits

/-! # Choosing a vanishing block tolerance and normalizing the quotient

The tolerance may depend on the graph. It is one plus the ceiling of the
cap times the fourth root of the normalized equality defect. This works on
the original sequence, including when the defect is exactly zero.
-/
namespace E713.Fan
open SimpleGraph Finset Filter
open scoped Classical Topology
variable {V : ℕ → Type*} [∀ i, Fintype (V i)] (G : ∀ i, SimpleGraph (V i))

theorem block_tolerance (hn : Tendsto (fun i => Fintype.card (V i)) atTop atTop)
    (hf : ∀ i, FanFree (G i) 9) (hr : Tendsto (fun i => rate (G i)) atTop (𝓝 (Real.sqrt 5))) :
    ∃ k : ℕ → ℕ, Tendsto (fun i => (k i : ℝ)/height (V i)) atTop (𝓝 0) ∧
      Tendsto (fun i => ((uncovered (G i) (height (V i)) (k i)).card : ℝ)/order (V i)) atTop (𝓝 0) := by
  let h i := height (V i)
  let n i := order (V i)
  let E i := variance (G i) (h i) + badTotal (G i) univ (level (V i))
  let e i := Real.sqrt (Real.sqrt (E i / n i ^ 2))
  let k i := 1 + ⌈(h i : ℝ)*e i⌉₊
  have ep (i) : 0 ≤ e i := Real.sqrt_nonneg _
  have Ep (i) : 0 ≤ E i := add_nonneg (variance_nonneg _ _) (Nat.cast_nonneg _)
  have er (i) : e i ^ 4 = E i / n i ^ 2 := by
    change (Real.sqrt (Real.sqrt _))^4 = _
    rw [show (4:ℕ) = 2*2 by decide,pow_mul,Real.sq_sqrt (Real.sqrt_nonneg _),Real.sq_sqrt (div_nonneg (Ep i) (sq_nonneg _))]
  have ez : Tendsto e atTop (𝓝 0) := by simpa only [Real.sqrt_zero] using (free_error_tendsto G hn hf hr).sqrt.sqrt
  have htop : Tendsto (fun i => (h i : ℝ)) atTop atTop := height_top hn
  have kp (i) : (0:ℝ) < k i := by dsimp only [k]; positivity
  have mul_le (i) : (h i : ℝ)*e i ≤ k i := (Nat.le_ceil _).trans (by dsimp only [k]; push_cast; linarith)
  have kr : Tendsto (fun i => (k i:ℝ)/h i) atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall (fun i => div_nonneg (kp i).le (Nat.cast_nonneg _))) _
      (show Tendsto (fun i => e i+2/(h i:ℝ)) atTop (𝓝 0) by simpa only [add_zero] using ez.add (htop.const_div_atTop 2))
    filter_upwards [htop.eventually_gt_atTop 0] with i hi
    apply (div_le_iff₀ hi).mpr
    have he := Nat.ceil_lt_add_one (mul_nonneg (Nat.cast_nonneg (h i)) (ep i))
    dsimp only [k]; push_cast; rw [add_mul,div_mul_cancel₀ _ hi.ne']; linarith
  have small : ∀ᶠ i in atTop, 5*k i < h i := by
    filter_upwards [htop.eventually_gt_atTop 0,kr.eventually_lt_const (show (0:ℝ)<1/5 by norm_num)] with i hi hi'
    have := (div_lt_iff₀ hi).mp hi'; exact_mod_cast (show (5:ℝ)*k i < h i by linarith)
  refine ⟨k,kr,?_⟩
  apply squeeze_zero' (Eventually.of_forall fun i => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) _
    (show Tendsto (fun i => e i^2) atTop (𝓝 0) by simpa only [zero_pow (by decide : 2 ≠ 0)] using ez.pow 2)
  filter_upwards [small,(order_top hn).eventually_gt_atTop 0] with i hk ni
  let u := (uncovered (G i) (h i) (k i)).card
  change (u:ℝ)/n i ≤ _
  have ub : (u:ℝ)*(k i:ℝ)^2 ≤ E i := uncovered_bound (A:=univ) (L:=level (V i)) (G i) hk
  have rle : root (V i) ≤ (h i:ℝ) := calc
    _ ≤ Real.sqrt 5 * root (V i) := le_mul_of_one_le_left (Real.sqrt_nonneg _) (by norm_num)
    _ ≤ _ := Nat.le_ceil _
  have nh : n i ≤ (h i:ℝ)^2 := by rw [show n i = root (V i)^2 from root_sq.symm]; exact pow_le_pow_left₀ (Real.sqrt_nonneg _) rle _
  have nn : 0 < n i := ni
  have eq : E i = n i^2 * e i^4 := by rw [er]; field_simp [nn.ne']
  have bnd : E i ≤ (e i^2 * n i) * (k i:ℝ)^2 := calc
    _ = n i^2 * e i^4 := eq
    _ ≤ (n i * (h i:ℝ)^2) * e i^4 := by rw [sq (n i)]; gcongr
    _ = (e i^2*n i)*((h i:ℝ)*e i)^2 := by ring
    _ ≤ _ := by gcongr; exact mul_le i
  exact (div_le_iff₀ nn).mpr ((mul_le_mul_iff_left₀ (sq_pos_of_pos (kp i))).mp (ub.trans bnd))

/-- Normalize the finite coverage and edge-loss bounds at any valid tolerance. -/
theorem quotient_limits (hn : Tendsto (fun i => Fintype.card (V i)) atTop atTop)
    (cap : ∀ i x, (G i).degree x ≤ height (V i)) (k : ℕ → ℕ)
    (hk : Tendsto (fun i => (k i : ℝ)/height (V i)) atTop (𝓝 0))
    (hu : Tendsto (fun i => ((uncovered (G i) (height (V i)) (k i)).card : ℝ)/order (V i)) atTop (𝓝 0)) :
    Tendsto (fun i => 5*(Fintype.card (Base (G i) (height (V i)) (k i)) : ℝ)/order (V i)) atTop (𝓝 1) ∧
    Tendsto (fun i => rate (baseGraph (G i) (height (V i)) (k i))) atTop (𝓝 1) := by
  let h i := height (V i)
  let n i := order (V i)
  let W i := Base (G i) (h i) (k i)
  let m i := order (W i)
  let B i := baseGraph (G i) (h i) (k i)
  let d i : ℝ := volume (B i)
  let u i : ℝ := (uncovered (G i) (h i) (k i)).card
  have size (i) : 5*m i + u i = n i := by dsimp only [m,u,n,order,h,W]; exact_mod_cast coverage_size (k:=k i) (G i) (cap i)
  have np := (order_top hn).eventually_gt_atTop 0
  have hp := (height_top hn).eventually_gt_atTop 0
  have mratio : Tendsto (fun i => 5*m i/n i) atTop (𝓝 1) := by
    have hd := (tendsto_const_nhds (x:=(1:ℝ))).sub hu
    rw [sub_zero] at hd; apply hd.congr'
    filter_upwards [np] with i hi; change 1-u i/n i = _; field_simp [show n i ≠ 0 from hi.ne']; linarith only [size i]
  refine ⟨mratio,?_⟩
  have zratio : Tendsto (fun i => 25*d i/(n i*h i)) atTop (𝓝 1) := by
    have lo := ((tendsto_const_nhds (x:=(1:ℝ))).sub (hk.const_mul 12)).sub (hu.const_mul 6)
    simp only [mul_zero,sub_zero] at lo
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lo tendsto_const_nhds
    · filter_upwards [np,hp] with i hn' hh
      have nn : 0 < n i := hn'; have hhp : (0:ℝ) < h i := hh
      have bl : n i*h i ≤ 25*d i + (12:ℝ)*k i*n i + 6*u i*h i := by dsimp only [n,h,d,B,u,order]; exact_mod_cast rectangle_lower (k:=k i) (G i) (cap i)
      change 1-12*((k i:ℝ)/h i)-6*(u i/n i) ≤ _
      field_simp [nn.ne',hhp.ne']; linarith only [bl]
    · filter_upwards [np,hp] with i hn' hh
      apply (div_le_iff₀ (mul_pos hn' hh)).mpr; rw [one_mul]; dsimp only [n,h,d,B,u,order]; exact_mod_cast rectangle_upper (k:=k i) (G i) (cap i)
  have mr : Tendsto (fun i => m i/n i) atTop (𝓝 (1/5:ℝ)) := by
    apply (mratio.div_const 5).congr'; exact Eventually.of_forall fun i => by dsimp; ring
  have s0 : (0:ℝ)<1/5 := by norm_num
  have den := mr.mul mr.sqrt
  have rat := ((zratio.mul (height_ratio hn)).div_const 25).div den (mul_pos s0 (Real.sqrt_pos.mpr s0)).ne'
  have value : 1*Real.sqrt 5/25/(1/5*Real.sqrt (1/5)) = 1 := by
    rw [Real.sqrt_div (by norm_num),Real.sqrt_one]; have hs : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    field_simp; nlinarith only [hs]
  rw [value] at rat; apply rat.congr'
  filter_upwards [np,hp,mr.eventually_const_lt s0] with i hi hh hm
  have nn : 0 < n i := hi; have hhp : (0:ℝ) < h i := hh
  have mp : 0 < m i := (div_pos_iff_of_pos_right nn).mp hm
  change 25*d i/(n i*h i) * ((h i:ℝ)/Real.sqrt (n i)) /25 / ((m i/n i)*Real.sqrt (m i/n i)) = rate (B i)
  rw [rate_vol,Real.sqrt_div mp.le]
  change _ = d i/(m i * Real.sqrt (m i))
  field_simp [nn.ne',hhp.ne',mp.ne',(Real.sqrt_pos.mpr nn).ne',(Real.sqrt_pos.mpr mp).ne']
end E713.Fan
