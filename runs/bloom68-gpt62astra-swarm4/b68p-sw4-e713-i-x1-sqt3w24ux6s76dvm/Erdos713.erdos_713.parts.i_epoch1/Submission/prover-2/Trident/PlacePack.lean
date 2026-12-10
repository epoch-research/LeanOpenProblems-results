import Submission.Trident.Fan

/-!
# Finite packing tools for trident placement

A block may have many labels and impose arbitrary internal constraints. If it can always
be placed off the occupied labels, the blocks can be placed with globally disjoint images.
-/

namespace Trident.Place
open Finset

/-- A useful sufficient form of finite Hall: even identical lists suffice when each list
has at least as many elements as there are requests. This also works for zero requests. -/
theorem allocate {A V : Type*} [Fintype A] (L : A → Finset V)
    (h : ∀ a, Fintype.card A ≤ (L a).card) : ∃ e : A ↪ V, ∀ a, e a ∈ L a := by
  classical
  obtain ⟨f,hf,hL⟩ := (all_card_le_biUnion_card_iff_existsInjective' L).mp (by
    intro s
    rcases s.eq_empty_or_nonempty with rfl | ⟨a,ha⟩
    · simp
    · exact (card_le_univ s).trans ((h a).trans (card_le_card (subset_biUnion_of_mem L ha))))
  exact ⟨⟨f,hf⟩,hL⟩

/-- Finite block induction. The local predicate `P` includes all constraints internal to a
block; `F₀` can contain labels preassigned before the induction begins. -/
theorem pack {I V : Type*} [Fintype I] (A : I → Type*) [∀ i, Fintype (A i)]
    (F₀ : Finset V) (P : (i : I) → (A i → V) → Prop)
    (step : ∀ i (F : Finset V), F.card ≤ F₀.card + Fintype.card (Σ j, A j) →
      ∃ e : A i ↪ V, P i e ∧ ∀ a, e a ∉ F) :
    ∃ e : (Σ i, A i) ↪ V, (∀ i, P i (fun a => e ⟨i,a⟩)) ∧ ∀ a, e a ∉ F₀ := by
  classical
  have partialPack (s : Finset I) : ∃ f : ∀ i, A i ↪ V,
      (∀ i ∈ s, P i (f i) ∧ ∀ a, f i a ∉ F₀) ∧
      ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ a b, f i a ≠ f j b := by
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨fun i => (step i ∅ (by simp)).choose, ?_⟩
      simp
    | @insert i s hi ih =>
      obtain ⟨f,hf,hpair⟩ := ih
      let images (j : I) := univ.map (f j)
      let old := s.biUnion images
      have hcard : old.card ≤ Fintype.card (Σ j, A j) := by
        rw [Fintype.card_sigma]
        exact card_biUnion_le.trans (by simpa [images] using
          (sum_le_univ_sum_of_nonneg (s := s) fun j => Nat.zero_le (Fintype.card (A j))))
      obtain ⟨g,hg,hfresh⟩ := step i (F₀ ∪ old)
        ((card_union_le ..).trans (Nat.add_le_add_left hcard _))
      have sep (j : I) (hj : j ∈ s) (a : A i) (b : A j) : g a ≠ f j b := by
        intro h
        exact hfresh a (h ▸ mem_union_right _ (mem_biUnion.mpr
          ⟨j,hj,mem_map.mpr ⟨b,mem_univ _,rfl⟩⟩))
      refine ⟨Function.update f i g, ?_, ?_⟩
      · intro j hj
        rcases mem_insert.mp hj with rfl | h
        · rw [Function.update_self]; exact ⟨hg, fun a ha => hfresh a (mem_union_left _ ha)⟩
        · rw [Function.update_of_ne (ne_of_mem_of_not_mem h hi)]; exact hf j h
      · intro j hj k hk hjk
        rcases mem_insert.mp hj with rfl | hjs <;> rcases mem_insert.mp hk with rfl | hks
        · exact (hjk rfl).elim
        · rw [Function.update_self, Function.update_of_ne hjk.symm]; exact sep k hks
        · rw [Function.update_self, Function.update_of_ne hjk]; exact fun a b => (sep j hjs b a).symm
        · rw [Function.update_of_ne (ne_of_mem_of_not_mem hjs hi),
              Function.update_of_ne (ne_of_mem_of_not_mem hks hi)]
          exact hpair j hjs k hks hjk
  obtain ⟨f,hf,hpair⟩ := partialPack univ
  let g (a : Σ i, A i) := f a.1 a.2
  have hg : Function.Injective g := by
    rintro ⟨i,a⟩ ⟨j,b⟩ h
    by_cases hij : i = j
    · subst j; exact congrArg (Sigma.mk i) ((f i).injective h)
    · exact (hpair i (mem_univ _) j (mem_univ _) hij a b h).elim
  exact ⟨⟨g,hg⟩,fun i => (hf i (mem_univ _)).1,fun a => (hf a.1 (mem_univ _)).2 a.2⟩

end Trident.Place
