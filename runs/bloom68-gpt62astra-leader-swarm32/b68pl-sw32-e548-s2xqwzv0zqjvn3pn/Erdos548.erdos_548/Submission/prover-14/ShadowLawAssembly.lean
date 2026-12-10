import Submission.Shadow4
import Submission.SlotDelete
import Submission.FirstGood23
import Submission.ShadowLaws27
import Submission.ShadowBridge22

/-! # The finite subset hitting-time cost obeys the edge-induction laws -/

namespace Erdos548.Shadow

open Finset ShadowGuest

variable {W : Type*} [DecidableEq W]

/-- The cost on a palette missing `z` counts the orders of the full palette in
which the labels immediately before `z` have not yet hit the family. -/
theorem cost_erase_before (R : Finset W) (z : W) (hz : z ∈ R) (F : Finset W → Prop)
    [DecidablePred F] (hF : Monotone F) :
    cost (R.erase z) F = ∑ l ∈ orders R, (if F (SlotDelete.before z l) then 0 else 1 : ℕ) := by
  exact ShadowBridge.erase_cost_eq (orders R) (orders (R.erase z))
    (SlotDelete.before z) F (tau F) (SlotDelete.sum_before R z hz)
    (fun l _ ↦ tau_le_length_succ F l) (fun _ _ _ h ↦ lt_tau_iff hF h)

/-- On any finite host, the raw permutation cost satisfies all four laws of
rooted-edge induction, with `(n−1)!` the mass of a dart that has no witness. -/
theorem shadowLaws [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj] :
    Laws H (Fintype.card W - 1).factorial cost := by
  refine ⟨cost_true, ?_, fun P _ _ _ _ _ _ h ↦ cost_product_le P h, ?_⟩
  · intro x y hxy
    have hy : y ∈ (univ : Finset W).erase x := by simpa using hxy.ne.symm
    rw [cost_false, pal, card_erase_add_one hy, card_erase_of_mem (mem_univ x), card_univ]
  · intro x F J hF hJ ht
    let R := (univ : Finset W).erase x
    have hN : H.neighborFinset x ⊆ R := fun z hz ↦
      mem_erase.mpr ⟨((H.mem_neighborFinset _ _).mp hz).ne.symm, mem_univ _⟩
    have hc : #(orders R) = (Fintype.card W - 1).factorial := by
      change #(orders (univ.erase x)) = _
      rw [card_orders, card_erase_of_mem (mem_univ x), card_univ]
    rw [← hc]
    exact FirstGood.cost_transfer cost (orders R) (fun _ hl ↦ (mem_orders.mp hl).symm) hN
      F J hF hJ ht (fun z hz P _ hP ↦ cost_erase_before R z (hN hz) P hP)

end Erdos548.Shadow
