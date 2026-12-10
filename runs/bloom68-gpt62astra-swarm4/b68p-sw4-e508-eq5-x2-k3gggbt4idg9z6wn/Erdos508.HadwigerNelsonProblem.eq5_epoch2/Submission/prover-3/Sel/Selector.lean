import Submission.Sel.Dilation
import Submission.Sel.GoodShift
import Submission.Sel.NullTransfer
import Submission.Sel.PosBoundary
import Submission.Sel.SeamPatch

/-! The alternating measurable selector obstruction for unit phase sums. -/
namespace HNSel
open Set MeasureTheory Sharp Seam HNSel.Dilation

private theorem no_patch {s : Pure} {b : Bool} {δ : ℝ} (P : DynamicsPatch s b δ) : False := by
  have acc (q : Bool) : RightAcc (arc s q) := by
    intro t ht; obtain ⟨x,hxt,hx⟩ := P.right t ht q; exact ⟨x,hx,hxt⟩
  apply equal_shift_contradiction P.radius (arc_open s b) (disj_arc s b).symm (acc (!b)) (acc b) P.left
    _ J_zero G_zero J_deriv.hasDerivAt (by norm_num) G_analytic G_deriv.hasDerivAt dilation_gt_one P.transfer
  intro y _ hy
  have he : (closure (arc s (!b)))ᶜ = arc s b := by simpa using (arc_compl s (!b)).symm
  rw [frontier_eq_closure_inter_closure,closure_closure,he] at hy
  exact border_of_two_closures hy.2 hy.1

/-- The opposite pure-phase mask of a regular selector with null essential border is not
three-colorable, with no regularity assumed of a putative coloring. -/
theorem no_three_null_border (s : Pure) (hn : volume s.border = 0) (c : ℂ → Fin 3) :
    ¬ ProperThree s.mask c := by
  obtain ⟨x,hx,h₁,h₂⟩ := s.exists_good hn
  intro hc
  obtain ⟨_,_,_,P⟩ := normalized_patch s x hx h₁ h₂ hc
  exact no_patch P

/-- Every alternating measurable selector has a non-three-colorable induced unit graph
on its actual opposite-phase sum mask, even after arbitrary planar null deletion. -/
theorem selector_obstruction (A : Set ℝ) (hm : MeasurableSet A) (hf : flip A)
    {N : Set ℂ} (hn : volume N = 0) (c : ℂ → Fin 3) : ¬ ProperThree (atomMask A Aᶜ \ N) c := by
  by_cases hF : volume (esupp A ∩ esupp Aᶜ) = 0
  · obtain ⟨s,he,hp,hq⟩ := pure_realization hm hf hF
    exact transfer_null_obstruction hf hp hq (no_three_null_border s (he ▸ hF)) hn c
  · exact no_three_positive_boundary A hm hf hF hn c

end HNSel