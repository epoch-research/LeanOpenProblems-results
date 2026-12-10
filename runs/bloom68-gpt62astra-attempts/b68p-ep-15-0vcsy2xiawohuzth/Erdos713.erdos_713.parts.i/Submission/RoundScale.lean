import Submission.SeqAPI

/-! # Transfer from the host scale to the base scale -/
namespace E713.Round
open Filter Topology
noncomputable section

/-- Four seats per label: the edge scale changes by eight and the squared
order by sixteen. State this independently of any particular rounding. -/
theorem change_scale {m n : ℕ → ℕ} (hn : Tendsto n atTop atTop) {a q : ℕ → ℝ}
    (seats : Tendsto (fun i => 4*(m i : ℝ)/(n i : ℝ)) atTop (𝓝 1))
    (edges : Tendsto (fun i => 16*a i/size32 (n i)) atTop (𝓝 1))
    (ex : Tendsto (fun i => q i/(n i : ℝ)^2) atTop (𝓝 0)) :
    Tendsto m atTop atTop ∧ Tendsto (fun i => 2*a i/size32 (m i)) atTop (𝓝 1) ∧
      Tendsto (fun i => q i/(m i : ℝ)^2) atTop (𝓝 0) := by
  let r (i : ℕ) := (m i : ℝ)/(n i : ℝ)
  have hr : Tendsto r atTop (𝓝 (1/4)) := by
    apply (seats.div_const 4).congr; intro i; dsimp only [r]; ring
  have rn : Tendsto (fun i => (n i : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hn
  have rm : Tendsto (fun i => (m i : ℝ)) atTop atTop := by
    apply (hr.pos_mul_atTop (by norm_num) rn).congr'
    filter_upwards [hn.eventually_gt_atTop 0] with i hi
    exact div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hi.ne')
  have hm : Tendsto m atTop atTop := tendsto_natCast_atTop_iff.mp rm
  have hs : Tendsto (fun i => size32 (m i)/size32 (n i)) atTop (𝓝 (1/8:ℝ)) := by
    have h := hr.mul hr.sqrt
    norm_num [Real.sqrt_div] at h
    apply h.congr; intro i
    dsimp [r,size32]; rw [Real.sqrt_div (Nat.cast_nonneg _)]; ring
  refine ⟨hm,?_,?_⟩
  · have h := edges.div (tendsto_const_nhds.mul hs (a := (8:ℝ))) (by norm_num)
    norm_num at h
    apply h.congr'
    filter_upwards [hn.eventually_gt_atTop 0,hm.eventually_gt_atTop 0] with i hi hj
    have pn : 0 < size32 (n i) := mul_pos (Nat.cast_pos.mpr hi) (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hi))
    have pm : 0 < size32 (m i) := mul_pos (Nat.cast_pos.mpr hj) (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hj))
    change (16*a i / size32 (n i))/(8*(size32 (m i)/size32 (n i))) = 2*a i / size32 (m i)
    field_simp [pn.ne',pm.ne']; ring
  · have h := ex.div (hr.pow 2) (by norm_num)
    norm_num at h
    apply h.congr'
    filter_upwards [hn.eventually_gt_atTop 0,hm.eventually_gt_atTop 0] with i hi hj
    dsimp only [r]; have pn : 0 < (n i : ℝ) := Nat.cast_pos.mpr hi
    have pm : 0 < (m i : ℝ) := Nat.cast_pos.mpr hj
    change (q i / (n i : ℝ)^2) / ((m i : ℝ)/(n i : ℝ))^2 = q i / (m i : ℝ)^2
    field_simp

end
end E713.Round
