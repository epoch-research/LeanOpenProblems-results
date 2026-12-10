import Submission.E571.Interfaces

/-! Greedy simultaneous choices with disjoint finite sets of images. -/

namespace E571.Heavy
open Finset Function

/-- Pack one block per index. The supply condition forbids only a bounded number
of vertices, even when the host is much larger. -/
lemma pack {I J V A : Type} [Fintype I] [Fintype J] (base : Finset V) (get : A → J → V)
    (ok : I → A → Prop) (supply : ∀ i (Z : Finset V), base ⊆ Z → Z.card ≤ base.card + Fintype.card I * Fintype.card J →
      ∃ a, ok i a ∧ Injective (get a) ∧ ∀ j, get a j ∉ Z) :
    ∃ f : I → A, (∀ i, ok i (f i)) ∧ Injective (fun t : I × J => get (f t.1) t.2) ∧
      ∀ i j, get (f i) j ∉ base := by
  classical
  let val (f : I → A) (t : I × J) := get (f t.1) t.2
  have aux (s : Finset I) : ∃ f : I → A, (∀ i ∈ s, ok i (f i)) ∧
      (∀ p q : I × J, p.1 ∈ s → q.1 ∈ s → val f p = val f q → p = q) ∧
      ∀ i ∈ s, ∀ j, get (f i) j ∉ base := by
    induction s using Finset.induction_on with
    | empty => exact ⟨fun i => (supply i base Subset.rfl (by omega)).choose, by simp⟩
    | insert i s hi ih =>
      obtain ⟨f,hf,hin,hb⟩ := ih
      let U := (s ×ˢ (univ : Finset J)).image (val f)
      have hu (k : I) (hk : k ∈ s) (j : J) : get (f k) j ∈ U :=
        mem_image_of_mem _ (mem_product.mpr ⟨hk,mem_univ j⟩ : (k,j) ∈ _)
      have hc : U.card ≤ Fintype.card I * Fintype.card J := by
        apply card_image_le.trans; rw [card_product, card_univ]; exact Nat.mul_le_mul_right _ (card_le_univ _)
      obtain ⟨a,ha,hai,haz⟩ := supply i (base ∪ U) subset_union_left ((card_union_le _ _).trans (Nat.add_le_add_left hc _))
      let g : I → A := fun k => if k = i then a else f k
      refine ⟨g,?_,?_,?_⟩
      · intro k hk
        rcases mem_insert.mp hk with rfl|hs
        · simpa [g] using ha
        · simpa [g,ne_of_mem_of_not_mem hs hi] using hf k hs
      · rintro ⟨k,j⟩ ⟨l,t⟩ hk hl he
        change get (g k) j = get (g l) t at he
        change k ∈ insert i s at hk; change l ∈ insert i s at hl
        by_cases ek : k = i <;> by_cases el : l = i <;> simp only [g, ek, el, if_true, if_false] at he
        · exact Prod.ext (ek.trans el.symm) (hai he)
        · exact False.elim (haz j (mem_union_right _ (he ▸ hu l ((mem_insert.mp hl).resolve_left el) t)))
        · exact False.elim (haz t (mem_union_right _ (he.symm ▸ hu k ((mem_insert.mp hk).resolve_left ek) j)))
        · exact hin (k,j) (l,t) ((mem_insert.mp hk).resolve_left ek) ((mem_insert.mp hl).resolve_left el) he
      · intro k hk j
        rcases mem_insert.mp hk with rfl|hk
        · simpa [g] using (fun h => haz j (mem_union_left U h) : get a j ∉ base)
        · simpa [g,ne_of_mem_of_not_mem hk hi] using hb k hk j
  obtain ⟨f,hf,hin,ha⟩ := aux univ
  exact ⟨f,fun i => hf i (mem_univ _),fun {p q} he => hin p q (mem_univ _) (mem_univ _) he,
    fun i => ha i (mem_univ _)⟩

end E571.Heavy
