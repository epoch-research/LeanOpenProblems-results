import Submission.CapGraftCore

/-! Finite greedy extensions of prescribed labels. -/
namespace Cap713.Sample
open Finset
open scoped Classical
noncomputable section

/-- Join two injective lists whose ranges are disjoint. -/
def joinLabels {A B V : Type*} (a : A ↪ V) (b : B ↪ V) (apart : ∀ i j, a i ≠ b j) : A ⊕ B ↪ V :=
  ⟨Sum.elim a b, by
    rintro (i|j) (k|l) h
    · exact congrArg Sum.inl (a.injective h)
    · exact (apart _ _ h).elim
    · exact (apart _ _ h.symm).elim
    · exact congrArg Sum.inr (b.injective h)⟩

/-- Slotwise injectivity together with disjoint private lists gives a single embedding. -/
def packLabels {I V : Type*} {S : I → Type*} (l : ∀ i, S i ↪ V) (home : I → Finset V)
    (sep : ∀ i j, i ≠ j → Disjoint (home i) (home j)) (hit : ∀ i k, l i k ∈ home i) : Sigma S ↪ V :=
  ⟨fun u => l u.1 u.2, by
    rintro ⟨i,a⟩ ⟨j,b⟩ (h : l i a = l j b)
    by_cases he : i = j
    · subst j; exact congrArg (Sigma.mk i) ((l i).injective h)
    · exact (disjoint_left.mp (sep i j he) (hit i a) (h ▸ hit j b)).elim⟩

/-- Reserve the entire left summand first, then choose one fresh label in each list.
The weak cardinal bound suffices since the current slot has not been reserved yet. -/
theorem extend_with_fresh {A B V : Type*} [Fintype A] [Fintype B] [Nonempty V]
    (base : A ↪ V) (list : B → Finset V) (large : ∀ j, Fintype.card (A ⊕ B) ≤ (list j).card) :
    ∃ f : A ⊕ B ↪ V, (∀ i, f (.inl i) = base i) ∧ ∀ j, f (.inr j) ∈ list j := by
  classical
  have aux (U : Finset B) : ∃ f : B → V, (∀ j ∈ U, f j ∈ list j) ∧
      (∀ i, ∀ j ∈ U, base i ≠ f j) ∧ (U : Set B).InjOn f := by
    induction U using Finset.induction_on with
    | empty => exact ⟨fun _ => Classical.choice inferInstance,by simp,by simp,by simp⟩
    | @insert u U hu ih =>
      obtain ⟨g,hg,hb,hi⟩ := ih
      let F := univ.image base ∪ U.image g
      have hF : F.card < (list u).card := calc
        _ ≤ (univ.image base).card + (U.image g).card := card_union_le ..
        _ ≤ Fintype.card A + U.card := Nat.add_le_add (card_image_le.trans_eq card_univ) card_image_le
        _ < Fintype.card A + Fintype.card B := Nat.add_lt_add_left (card_lt_univ_of_notMem hu) _
        _ ≤ _ := by simpa only [Fintype.card_sum] using large u
      obtain ⟨v,hv⟩ := sdiff_nonempty_of_card_lt_card hF
      obtain ⟨hv,hvF⟩ := mem_sdiff.mp hv
      have hbase (i : A) : base i ≠ v := fun he => hvF (mem_union_left _ (mem_image.mpr ⟨i,mem_univ _,he⟩))
      have hprev (j : B) (hj : j ∈ U) : g j ≠ v := fun he => hvF (mem_union_right _ (mem_image.mpr ⟨j,hj,he⟩))
      refine ⟨Function.update g u v,?_,?_,?_⟩
      · intro j hj; rcases mem_insert.mp hj with rfl|hj
        · simpa using hv
        · simpa [Function.update_of_ne (ne_of_mem_of_not_mem hj hu)] using hg j hj
      · intro i j hj; rcases mem_insert.mp hj with rfl|hj
        · simpa using hbase i
        · simpa [Function.update_of_ne (ne_of_mem_of_not_mem hj hu)] using hb i j hj
      · intro j hj k hk he
        by_cases hj' : j = u <;> by_cases hk' : k = u
        · exact hj'.trans hk'.symm
        · subst j; exact (hprev _ ((mem_insert.mp hk).resolve_left hk') (by simpa [Function.update_of_ne hk'] using he.symm)).elim
        · subst k; exact (hprev _ ((mem_insert.mp hj).resolve_left hj') (by simpa [Function.update_of_ne hj'] using he)).elim
        · exact hi ((mem_insert.mp hj).resolve_left hj') ((mem_insert.mp hk).resolve_left hk')
            (by simpa [Function.update_of_ne hj',Function.update_of_ne hk'] using he)
  obtain ⟨f,hf,hbase,hi⟩ := aux univ
  exact ⟨joinLabels base ⟨f,fun _ _ he => hi (mem_univ _) (mem_univ _) he⟩
    (fun i j => hbase i j (mem_univ _)),fun _ => rfl,fun j => hf j (mem_univ _)⟩

end
end Cap713.Sample
