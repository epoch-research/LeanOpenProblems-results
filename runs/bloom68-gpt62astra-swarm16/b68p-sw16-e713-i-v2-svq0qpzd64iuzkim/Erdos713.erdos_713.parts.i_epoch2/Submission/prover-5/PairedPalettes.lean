import FormalConjecturesUtil

/-!
# Splitting two path palettes

The endpoints of the pages of each square-book around a center form a matching.
The two matchings can conflict arbitrarily; one can still select `d` pages of
each with disjoint internal vertices if both palettes have size at least `2*d+1`.
-/

open Finset

namespace Erdos713.Palette

private abbrev Slot (m : ℕ) := Fin m × Bool

private def touches {m : ℕ} (π : Equiv.Perm (Slot m)) (s : Finset (Fin m)) : Finset (Fin m) :=
  (s ×ˢ (univ : Finset Bool)).image (fun a ↦ (π a).1)

private lemma touches_insert {m : ℕ} (π : Equiv.Perm (Slot m)) (s : Finset (Fin m)) (i : Fin m) :
    touches π (insert i s) = insert (π (i, false)).1 (insert (π (i, true)).1 (touches π s)) := by
  ext j
  simp only [touches, mem_image, mem_product, mem_insert, mem_univ, and_true]
  constructor
  · rintro ⟨⟨a,b⟩,h,h'⟩
    rcases h with rfl | h
    · cases b <;> simp_all
    · exact .inr (.inr ⟨(a,b),h,h'⟩)
  · rintro (h|h|⟨a,h,h'⟩)
    · exact ⟨(i,false),.inl rfl,h.symm⟩
    · exact ⟨(i,true),.inl rfl,h.symm⟩
    · exact ⟨a,.inr h,h'⟩

private lemma exists_boundary {m : ℕ} (π : Equiv.Perm (Slot m)) {s : Finset (Fin m)}
    (h : s.card < (touches π s).card) : ∃ p : Slot m, p.1 ∉ s ∧ (π p).1 ∈ touches π s := by
  by_contra! hn
  have hs : touches π s ×ˢ (univ : Finset Bool) ⊆ (s ×ˢ univ).map π.toEmbedding := by
    intro p hp
    have hmem := (mem_product.mp hp).1
    have hi : (π.symm p).1 ∈ s := by
      by_contra h'
      have h'' := hn (π.symm p) h'
      exact h'' (by simpa using hmem)
    exact mem_map.mpr ⟨π.symm p, mem_product.mpr ⟨hi, mem_univ _⟩, by simp⟩
  have hcard := card_le_card hs
  simp only [card_map, card_product, card_univ, Fintype.card_bool] at hcard
  omega

private lemma bounded_touches {m : ℕ} (π : Equiv.Perm (Slot m)) {k : ℕ} (hk : k ≤ m) :
    ∃ s : Finset (Fin m), s.card = k ∧ (touches π s).card ≤ k+1 := by
  induction k with
  | zero => exact ⟨∅, rfl, by simp [touches]⟩
  | succ k ih =>
    obtain ⟨s,hs,hb⟩ := ih (by omega)
    by_cases h : s.card < (touches π s).card
    · obtain ⟨⟨i,b⟩,hi,hj⟩ := exists_boundary π h
      refine ⟨insert i s, by simp [hi,hs], ?_⟩
      rw [touches_insert]
      cases b with
      | false =>
        rw [insert_comm, insert_eq_of_mem hj]
        have ht := card_insert_le (π (i,true)).1 (touches π s)
        omega
      | true =>
        rw [insert_eq_of_mem hj]
        have ht := card_insert_le (π (i,false)).1 (touches π s)
        omega
    · have hne : s ≠ univ := by
        intro he
        have hsm : s.card = m := by simp [he]
        omega
      obtain ⟨i,hi⟩ : ∃ i, i ∉ s := by
        by_contra! hall
        exact hne (eq_univ_iff_forall.mpr hall)
      refine ⟨insert i s, by simp [hi,hs], ?_⟩
      rw [touches_insert]
      have h₁ := card_insert_le (π (i,true)).1 (touches π s)
      have h₂ := card_insert_le (π (i,false)).1 (insert (π (i,true)).1 (touches π s))
      omega

private lemma extends_overlap {α V : Type*} [Finite α] (M N : α ↪ V) :
    ∃ π : Equiv.Perm α, ∀ i j, M i = N j → π i = j := by
  let T := { z : α × α // M z.1 = N z.2 }
  let f (t : T) := t.val.1
  let g (t : T) := t.val.2
  have hf : Function.Injective f := by
    intro a b h
    exact Subtype.ext (Prod.ext h (N.injective (a.property.symm.trans ((congrArg M h).trans b.property))))
  have hg : Function.Injective g := by
    intro a b h
    exact Subtype.ext (Prod.ext (M.injective (a.property.trans ((congrArg N h).trans b.property.symm))) h)
  obtain ⟨π,hπ⟩ := Equiv.Perm.exists_extending_pair f g hf hg
  exact ⟨π, fun i j hij ↦ hπ ⟨(i,j), hij⟩⟩

/-- Pick `d` edges from each of two matchings of size `m ≥ 2d+1` such that none
of the endpoints of the first chosen matching is an endpoint of the second one.
Each input embedding describes a matching by its endpoints, two per index. -/
theorem pair_split {m d : ℕ} {V : Type*} (hm : 2*d+1 ≤ m)
    (M N : (Fin m × Bool) ↪ V) :
    ∃ I J : Finset (Fin m), I.card = d ∧ J.card = d ∧
      ∀ i ∈ I, ∀ j ∈ J, ∀ b c : Bool, M (i,b) ≠ N (j,c) := by
  obtain ⟨π,hπ⟩ := extends_overlap M N
  obtain ⟨I,hI,hb⟩ := bounded_touches π (show d ≤ m by omega)
  have hc : d ≤ (univ \ touches π I).card := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
    omega
  obtain ⟨J,hJ',hJ⟩ := exists_subset_card_eq hc
  refine ⟨I, J, hI, hJ, ?_⟩
  intro i hi j hj b c heq
  apply (mem_sdiff.mp (hJ' hj)).2
  exact mem_image.mpr ⟨(i,b),mem_product.mpr ⟨hi, mem_univ _⟩, congrArg Prod.fst (hπ _ _ heq)⟩

#print axioms pair_split

end Erdos713.Palette
