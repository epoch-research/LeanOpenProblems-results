import Submission.ShellDef

/-! # Combining the terminal prime blocks on the common subtree -/

set_option autoImplicit false
noncomputable section
namespace E970.Tree
open Real Finset Filter

/-- At an even vertex in the terminal sector, the entire prime band lies
below the cutoff since `0.48 * 2.04 < 1`. Its total gain is therefore
bounded by the fund at the vertex. -/
private lemma shell_sum {Y L : ℝ} {Z d z : ℕ} {F : Fund} (hF : Carry Y Z F L)
    (hn : Node Y true d z) (hz : z ≤ Z) (ht : L ≤ log (Y/d))
    (htip : log (Y/d) ≤ 2.04 * log z) :
    ∑ p ∈ pr (exp (0.465 * log (Y/d))) (exp (0.48 * log (Y/d))), F false (d*p) p ≤
      F true d z := by
  refine le_trans ?_ (hF.step true d z hn hz ht)
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ hF.nonneg _ _ _)
  intro p hp
  obtain ⟨hp, _, hu⟩ := mem_pr.mp hp
  refine mem_kids.mpr ⟨?_, hp, Or.inl rfl⟩
  have hz0 : (0 : ℝ) < z := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) hn.live.hz)
  apply Nat.cast_lt (α := ℝ) |>.mp
  exact hu.trans_lt ((lt_log_iff_exp_lt hz0).mp (by linarith only [htip, hn.live.log_pos]))

/-- Sum the gains from `Pocket` across a fixed band of the logarithmic axis,
then apply the common subtree inequality at the terminal vertex. -/
theorem shell (hb : Bands) (hc : Common) (hp : Pocket) : Shell := by
  obtain ⟨c, hc0, hband⟩ := hb 0.465 0.475 0.48 (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨T, hband⟩ := eventually_atTop.mp hband
  refine ⟨c/400, by positivity, ?_⟩
  intro A D K hA hD hK
  have he : Tendsto (fun X : ℝ ↦ log (log X)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_log_atTop
  filter_upwards [hp A D K hA hD hK, eventually_gt_atTop 0] with B hpB hB
  have hL : Tendsto (fun X : ℝ ↦ 2*B*log (log X)) atTop atTop :=
    he.const_mul_atTop (by positivity)
  filter_upwards [hpB, he.eventually (eventually_ge_atTop 0),
    hL.eventually (eventually_ge_atTop (2*K)), hL.eventually (eventually_ge_atTop 1000),
    hL.eventually (eventually_ge_atTop T)] with X hpX he0 hLK hL0 hLT
  intro R S hl a G hG d z hn hz hlo hhi htip
  have hF := hc X R S K (2*B*log (log X)) a G hl hG hLK
  let W := width X R S / d
  let H := A/400 * log (log X) * (block R).card * (block S).card * W / (log W)^2
  let f := fun p : ℕ ↦ rectangle G R S false (d*p) p
  have hW : 0 < W := div_pos hl.hy (Nat.cast_pos.mpr hn.pos)
  have hH : 0 ≤ H := by
    have hA0 := zero_lt_one.trans_le hA
    unfold H
    positivity
  calc
    _ = c * H := by unfold H W; ring
    _ ≤ ∑ p ∈ pr (exp (0.465 * log W)) (exp (0.48 * log W)), f p := by
      refine hband (log W) (hLT.trans hlo) f H (fun _ ↦ hF.nonneg _ _ _) hH ?_
      intro P hP hpl hpu
      have hbox : Box X R S W P d z :=
        ⟨hl, hn.pos, hn.rough, hz, hW, rfl, hL0.trans hlo, htip, hP, hpl, hpu⟩
      exact hpX R S W P d z hbox hlo hhi a G hG
    _ ≤ _ := shell_sum hF hn hz hlo htip

end E970.Tree
