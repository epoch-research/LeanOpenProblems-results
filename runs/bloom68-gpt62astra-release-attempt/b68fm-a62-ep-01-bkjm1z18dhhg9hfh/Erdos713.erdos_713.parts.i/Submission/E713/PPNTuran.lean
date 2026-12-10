import Submission.E713.PrismCutDefs

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! A finite, ordered-pair form of the Turán bound, with the diagonal removed. -/
noncomputable section
open Finset SimpleGraph
open scoped Classical
namespace Erdos713Partial.Prism.PPN

lemma missing_pairs {I : Type} (S : Finset I) (H : SimpleGraph S) (cf : H.CliqueFree (127+1))
    (bad : Finset (I × I)) (covers : ∀ a b : S, a ≠ b → ¬H.Adj a b → (a.val,b.val) ∈ bad)
    (big : 256 ≤ S.card) : S.card ^ 2 ≤ 254 * bad.card := by
  have t : H.edgeFinset.card ≤ (turanGraph (Fintype.card S) 127).edgeFinset.card :=
    cf.card_edgeFinset_le.trans_eq card_edgeFinset_turanGraph.symm
  have tur := (Nat.mul_le_mul_left (2*127) t).trans mul_card_edgeFinset_turanGraph_le
  rw [Fintype.card_coe] at tur
  let U := (univ : Finset S).offDiag
  let edge (p : S × S) := H.Adj p.1 p.2
  have adj_count : (U.filter edge).card ≤ 2*H.edgeFinset.card := by
    rw [two_mul_card_edgeFinset]; apply card_le_card
    exact fun _ h ↦ mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩
  have non_count : (U.filter (fun p ↦ ¬edge p)).card ≤ bad.card := by
    apply card_le_card_of_injOn (fun p ↦ (p.1.val,p.2.val))
    · intro p hp
      obtain ⟨hm,hn⟩ := mem_filter.mp hp
      exact covers _ _ (mem_offDiag.mp hm).2.2 hn
    · exact fun _ _ _ _ eq ↦ Prod.ext (Subtype.ext (congrArg Prod.fst eq)) (Subtype.ext (congrArg Prod.snd eq))
  have total := card_filter_add_card_filter_not (s := U) edge
  have hu : U.card = S.card*S.card - S.card := by simp [U,offDiag_card]
  have sqlo : 254*S.card ≤ S.card*S.card := Nat.mul_le_mul_right _ (by omega)
  norm_num at tur
  rw [sq] at tur ⊢
  omega

end Erdos713Partial.Prism.PPN
