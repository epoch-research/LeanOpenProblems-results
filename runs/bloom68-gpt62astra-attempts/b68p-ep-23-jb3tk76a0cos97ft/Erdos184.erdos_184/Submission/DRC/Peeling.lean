import Mathlib

/-! Finite iteration with an extractor. At each step the recursion is on a
strictly smaller set, and the number of labels is charged to the sizes
of the disjoint extracted pieces. -/

noncomputable section
open Finset
namespace EG.DRC

open scoped Classical in
lemma peel {V ι : Type*} [Inhabited ι] (port : ι → Finset V) (ok : ι → Prop)
    (s cut : ℕ) (hs : 0 < s) (A : Finset V)
    (get : ∀ T ⊆ A, cut < T.card → ∃ c, port c ⊆ T ∧ s ≤ (port c).card ∧ ok c) :
    ∃ (r : ℕ) (cs : ℕ → ι), r*s ≤ A.card ∧
      (∀ i < r, port (cs i) ⊆ A ∧ ok (cs i)) ∧
      (A \ (range r).biUnion (fun i ↦ port (cs i))).card ≤ cut := by
  classical
  induction A using Finset.strongInductionOn with
  | _ T ih =>
    by_cases hsmall : T.card ≤ cut
    · exact ⟨0, fun _ ↦ default, by simp, by simp, by simpa using hsmall⟩
    obtain ⟨c,hc,hl,hgood⟩ := get T (Subset.rfl) (lt_of_not_ge hsmall)
    have hlt := sdiff_ssubset hc (card_pos.mp (hs.trans_le hl))
    obtain ⟨r,cs,hr,hcs,hrest⟩ := ih (T \ port c) hlt
      (fun T' h' ↦ get T' (h'.trans sdiff_subset))
    let cs' := Function.update cs r c
    have hnew : cs' r = c := Function.update_self ..
    have hold {i} (hi : i < r) : cs' i = cs i := Function.update_of_ne hi.ne ..
    refine ⟨r+1, cs', ?_, ?_, ?_⟩
    · rw [Nat.succ_mul]
      exact (Nat.add_le_add hr hl).trans_eq (card_sdiff_add_card_eq_card hc)
    · intro i hi
      rcases (Nat.lt_succ_iff.mp hi).lt_or_eq with hi | rfl
      · rw [hold hi]; exact ⟨(hcs i hi).1.trans sdiff_subset, (hcs i hi).2⟩
      · rw [hnew]; exact ⟨hc,hgood⟩
    · have he : (range r).biUnion (fun i ↦ port (cs' i)) = (range r).biUnion (fun i ↦ port (cs i)) :=
        biUnion_congr rfl fun i hi ↦ congrArg port (hold (mem_range.mp hi))
      rw [range_add_one, biUnion_insert, hnew, he]
      exact (sdiff_sdiff T (port c) ((range r).biUnion fun i ↦ port (cs i))) ▸ hrest

end EG.DRC
