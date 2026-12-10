import Submission.Upper.BounceThin

/-! # Peeling a reversible multigraph of witnessed transitions

The key is the *entire* star, not just its center. Peel on two formal
sides and then include the reverses of the retained witnesses. -/

namespace Erdos571.Local.Middle
open Finset Batch

open Classical in
/-- Strictly more witnesses than the two deletion budgets leave a nonempty
reversal-closed core. The degree counts actual witnesses, not neighbors. -/
theorem prune_multidegree {I S : Type*} (E : Finset I) (states : Finset S) (src dst : I → S)
    (rev : I → I) (inv : Function.Involutive rev) (swap : ∀ e, src (rev e) = dst e)
    (closed : ∀ e ∈ E, rev e ∈ E) (hs : ∀ e ∈ E, src e ∈ states) {u : ℕ}
    (many : states.card*u + states.card*u < E.card) :
    ∃ B ⊆ E, B.Nonempty ∧ (∀ e ∈ B, rev e ∈ B) ∧
      ∀ e ∈ B, u ≤ (binAt B src (src e)).card := by
  classical
  obtain ⟨P,sub,loss,hsP,hdP⟩ := Bounce.thin_two E src dst u u
  have fee (key : I → S) (ok : ∀ e ∈ E, key e ∈ states) : Bounce.fee key u E ≤ states.card*u := by
    rw [Bounce.fee_eq]; exact Nat.mul_le_mul_right _ (card_le_card (image_subset_iff.mpr ok))
  have f₁ := fee src hs
  have f₂ := fee dst fun e he ↦ swap e ▸ hs (rev e) (closed e he)
  have pos : P.Nonempty := card_pos.mp (by omega)
  let B := P ∪ P.image rev
  have inc : P ⊆ B := subset_union_left
  have inc' (e) (he : e ∈ P) : rev e ∈ B := mem_union_right _ (mem_image_of_mem _ he)
  refine ⟨B,union_subset sub (image_subset_iff.mpr fun e he ↦ closed e (sub he)),pos.mono inc,?_,?_⟩
  · intro e he; rcases mem_union.mp he with he | he
    · exact inc' _ he
    · obtain ⟨p,hp,rfl⟩ := mem_image.mp he; simpa [inv p] using inc hp
  · intro e he; rcases mem_union.mp he with he | he
    · exact (hsP e he).trans (card_le_card (filter_subset_filter _ inc))
    · obtain ⟨p,hp,rfl⟩ := mem_image.mp he
      rw [swap]; apply (hdP p hp).trans
      apply card_le_card_of_injOn rev _ inv.injective.injOn
      intro q hq; obtain ⟨hq,eq⟩ := mem_filter.mp hq
      exact mem_filter.mpr ⟨inc' _ hq,(swap q).trans eq⟩

end Erdos571.Local.Middle
