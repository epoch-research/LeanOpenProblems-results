import Submission.E571.Interfaces

/-! An integral greedy packing bound, counting the chosen point itself in
its conflict neighborhood. -/
namespace E571.Light
open Finset
open scoped Classical in
lemma thin {α : Type*} (R : α → α → Prop) [DecidableRel R] (hr : ∀ p, R p p) (hs : ∀ {p q}, R p q → R q p)
    (S : Finset α) (b : ℕ) (hb : ∀ p ∈ S, (S.filter (R p)).card ≤ b) :
    ∃ T ⊆ S, (T : Set α).Pairwise (fun p q => ¬R p q) ∧ S.card ≤ b*T.card := by
  classical
  induction S using Finset.strongInduction with
  | H S ih =>
    by_cases hn : S.Nonempty
    · obtain ⟨p,hp⟩ := hn
      let A := S.filter (R p)
      let U := S \ A
      have hpa : p ∈ A := mem_filter.mpr ⟨hp,hr p⟩
      have hup : p ∉ U := fun hh => (mem_sdiff.mp hh).2 hpa
      have hu : U ⊂ S := Finset.ssubset_iff_subset_ne.mpr ⟨sdiff_subset,fun he => hup (he ▸ hp)⟩
      have hsub : U ⊆ S := hu.subset
      obtain ⟨T,hT,hpair,hle⟩ := ih U hu (fun q hq =>
        (card_le_card (filter_subset_filter _ hsub)).trans (hb q (hsub hq)))
      refine ⟨insert p T,insert_subset hp (hT.trans hsub),?_,?_⟩
      · intro x hx y hy hxy
        rcases mem_insert.mp hx with rfl|hxT <;> rcases mem_insert.mp hy with rfl|hyT
        · exact (hxy rfl).elim
        · exact fun h => (mem_sdiff.mp (hT hyT)).2 (mem_filter.mpr ⟨hsub (hT hyT),h⟩)
        · exact fun h => (mem_sdiff.mp (hT hxT)).2 (mem_filter.mpr ⟨hsub (hT hxT),hs h⟩)
        · exact hpair hxT hyT hxy
      · have hc : S.card ≤ U.card + A.card := card_le_card_sdiff_add_card
        rw [card_insert_of_notMem (fun hm => hup (hT hm)),Nat.mul_succ]
        exact hc.trans (Nat.add_le_add hle (hb p hp))
    · rw [not_nonempty_iff_eq_empty.mp hn]; exact ⟨∅,Subset.rfl,by simp,by simp⟩
end E571.Light
