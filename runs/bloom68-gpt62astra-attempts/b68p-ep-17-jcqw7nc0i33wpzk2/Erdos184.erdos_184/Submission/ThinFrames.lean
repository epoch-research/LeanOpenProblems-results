import Submission.ThinFramesBlocks
import Submission.ThinFramesScale

/-!
# Framing the entire clean thin-edge layer (§3)

The fibers of the unordered endpoint-class map partition `g.thinClean` as
multisets. Color and frame each fiber separately; charge the color overhead
to the number of class pairs and the full batches to the number of edges.
The additive incidence ledger is evaluated only after this partition is
reassembled, so the final load is `D`, with no class or color factor.
-/

namespace EG184
namespace ThinFrames

/-- Detailed pre-routing bound. At every vertex the load is bounded by the
number of clean thin edges actually incident to that vertex. -/
theorem framed_thinClean (g : Region) : Framed g g.thinClean.val
    (4*(g.us.card^2*g.D) + g.thinClean.card / width g) := by
  have hD := two_le_D g
  let price (z : Sym2 (Finset ℕ)) := 4*g.D + (block g z).card / width g
  have H := Framed.sum (labels g) (fun z => (block g z).val) price (by
    intro z hz
    obtain ⟨U,hu,V,hv,hn,_,rfl⟩ := label_spec g hz
    exact block_framed hu hv hn hD (block g s(U,V)) (Finset.filter_subset ..)
      (fun _ he => block_crosses g he))
  rw [block_partition] at H
  apply H.mono
  have hm (e : Edge) (he : e ∈ g.thinClean) : tag g e ∈ labels g := Finset.mem_image_of_mem _ he
  have hw : 0 < width g := by unfold width; omega
  have hdiv := div_sum_fibers g.thinClean (labels g) (tag g) hm hw
  unfold price
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
  exact Nat.add_le_add ((Nat.mul_le_mul_right _ (labels_card_le g)).trans_eq (by ring)) hdiv

end ThinFrames

/-- All interior thin frames, including the odd-matching singleton payments.
The constant `5` is absolute; both inequalities use natural-number floors. -/
theorem thin_frames (g : Region) :
    ∃ B : Framing g.thinClean.val, B.price ≤ 5*g.s ∧ B.OK g g.D := by
  obtain ⟨B,hp,locals,ends⟩ := ThinFrames.framed_thinClean g
  have pairs := ThinFrames.pair_budget g
  have edges := ThinFrames.edge_budget g g.thinClean_card_le
  exact ⟨B, by omega, locals, fun w _ =>
    (ends w).trans (ThinFrames.clean_incidence g (fun _ h => h) w)⟩

end EG184
