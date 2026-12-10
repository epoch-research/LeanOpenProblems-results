import Submission.SeqAPI
import Submission.RoundBlow
import Submission.RoundScale

/-! # Equality to a four-fold blow-up (§6)

The limits are on the original sequence, not a subsequence. Full blocks
are contained in the layout graph; reflection only removes base edges and
never changes the number of base labels.
-/
namespace E713
open Finset SimpleGraph Filter Topology Round
open scoped Classical
noncomputable section

theorem hasSeedSeq_of_layoutSeq (hR : ReflectionBound) {n : ℕ → ℕ} (hn : Tendsto n atTop atTop) :
    HasLayoutSeq n → HasSeedSeq n := by
  rintro ⟨G,L,D₀,avoid,trim₀,edges,err,var⟩
  let D := max D₀ 0
  have hD : 0 ≤ D := le_max_right ..
  have trim (i) : DegTrim D (G i) := fun v => (trim₀ i v).trans
    (mul_le_mul_of_nonneg_right (le_max_left ..) (Real.sqrt_nonneg _))
  obtain ⟨hd,hj,ht,hq⟩ := statistics hn L trim edges err var
  have reject := rejected_limit L hD trim hj ht hq err var
  let w (i : ℕ) := ((unsafeFlags (L i)).card : ℝ)/size32 (n i)
  have hw : Tendsto w atTop (𝓝 0) := by
    apply squeeze_zero (a := w) (fun i => by dsimp [w]; positivity)
      (b := fun i => 72*(((rejected (L i)).card : ℝ)/size32 (n i)))
    · apply Eventually.of_forall; intro i
      have h : ((unsafeFlags (L i)).card : ℝ) ≤ 72*((rejected (L i)).card : ℝ) := by
        exact_mod_cast unsafe_card (L i)
      simpa only [w,mul_div_assoc] using div_le_div_of_nonneg_right h (by positivity : 0 ≤ size32 (n i))
    · simpa using tendsto_const_nhds.mul reject (a := (72:ℝ))
  choose m B free size missing lo hi exc using fun i => finite_seed (L i) hR (avoid i)
  simp only [rt,Fintype.card_fin] at size missing hi
  have seats : Tendsto (fun i => 4*(m i : ℝ)/(n i : ℝ)) atTop (𝓝 1) := by
    have lower := (tendsto_const_nhds (x := (1:ℝ))).sub (hw.add hd)
    simp only [add_zero,sub_zero] at lower
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lower tendsto_const_nhds
    · filter_upwards [hn.eventually_gt_atTop 0] with i pos
      have np : 0 < (n i : ℝ) := Nat.cast_pos.mpr pos
      have sp := Real.sqrt_pos.mpr np
      have b := div_le_div_of_nonneg_right (missing i) (mul_pos np sp).le
      have cancel (x : ℝ) : Real.sqrt (n i)*x/((n i : ℝ)*Real.sqrt (n i)) = x/(n i : ℝ) := by
        rw [mul_comm (n i : ℝ),mul_div_mul_left _ _ sp.ne']
      rw [cancel,sub_div,div_self np.ne',add_div] at b
      change 1 - (w i + dev (G i)/size32 (n i)) ≤ _
      dsimp only [w,size32]; linarith only [b]
    · filter_upwards [hn.eventually_gt_atTop 0] with i pos
      apply (div_le_one (Nat.cast_pos.mpr pos)).mpr
      exact_mod_cast size i
  have rn : Tendsto (fun i => (n i : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hn
  have root := Real.tendsto_sqrt_atTop.comp rn
  have hz : Tendsto (fun i => ec (G i)/size32 (n i)) atTop (𝓝 1) := edges
  have be : Tendsto (fun i => 16*ec (B i)/size32 (n i)) atTop (𝓝 1) := by
    have lower := (hz.sub hw).sub (root.const_div_atTop 160000)
    simp only [sub_zero] at lower
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lower hz
    · filter_upwards [hn.eventually_gt_atTop 0] with i pos
      have np : 0 < (n i : ℝ) := Nat.cast_pos.mpr pos
      have b := div_le_div_of_nonneg_right (hi i) (by positivity : 0 ≤ size32 (n i))
      have cancel : 160000*(n i : ℝ)/size32 (n i) = 160000/Real.sqrt (n i) := by
        rw [size32,mul_comm (160000:ℝ),mul_div_mul_left _ _ np.ne']
      rw [add_div,add_div,cancel] at b
      change ec (G i)/size32 (n i) - w i - 160000/Real.sqrt (n i) ≤ _
      dsimp only [w]; linarith only [b]
    · exact .of_forall fun i => div_le_div_of_nonneg_right (lo i) (by positivity)
  have bx : Tendsto (fun i => (excess (B i) 1 : ℝ)/(n i : ℝ)^2) atTop (𝓝 0) :=
    squeeze_zero (fun i => by positivity) (.of_forall fun i =>
      div_le_div_of_nonneg_right (Nat.cast_le.mpr (exc i)) (sq_nonneg _)) ht
  obtain ⟨hm,em,xm⟩ := change_scale hn seats be bx
  exact ⟨m,B,hm,seats,free,em,xm⟩

end
end E713
