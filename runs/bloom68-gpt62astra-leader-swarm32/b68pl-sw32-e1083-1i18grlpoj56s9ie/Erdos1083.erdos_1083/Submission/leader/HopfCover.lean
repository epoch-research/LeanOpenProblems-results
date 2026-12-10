import FormalConjecturesUtil

/-!
# Covering orthogonality-exceptional pairs by coordinate fibers

Given left/right coordinates on a finite family and a unit representative in a
real inner product space, suppose differing on both coordinates necessitates
orthogonality. A maximal matching in the coordinate bipartite graph covers the
family using at most twice the ambient dimension many coordinate fibers.
-/

namespace Erdos1083.HopfCover

open Finset Module

variable {α β γ E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- Matching witnesses whose left and right coordinate fibers cover the input. -/
theorem exists_matching (s : Finset α) (left : α → β) (right : α → γ) (w : α → E)
    (unit : ∀ i ∈ s, ‖w i‖ = 1)
    (orth : ∀ i ∈ s, ∀ j ∈ s, left i ≠ left j → right i ≠ right j →
      inner ℝ (w i) (w j) = 0) :
    ∃ t ⊆ s, t.card ≤ finrank ℝ E ∧ Set.InjOn left (t : Set α) ∧
      Set.InjOn right (t : Set α) ∧ ∀ i ∈ s, ∃ j ∈ t, left i = left j ∨ right i = right j := by
  classical
  let B := s.powerset.filter (fun t : Finset α ↦ Set.InjOn left (t : Set α) ∧
    Set.InjOn right (t : Set α))
  have hmem (t : Finset α) : t ∈ B ↔ t ⊆ s ∧ Set.InjOn left (t : Set α) ∧
      Set.InjOn right (t : Set α) := by simp [B]
  have hne : B.Nonempty := ⟨∅, by simp [B]⟩
  obtain ⟨t, htb, hmax⟩ := B.exists_max_image Finset.card hne
  obtain ⟨hts, hl, hr⟩ := (hmem t).mp htb
  have horth : Orthonormal ℝ (fun j : t ↦ w j) := by
    refine ⟨fun i ↦ unit _ (hts i.2), ?_⟩
    intro i j hij
    apply orth _ (hts i.2) _ (hts j.2)
    · exact fun h ↦ hij (Subtype.ext (hl i.2 j.2 h))
    · exact fun h ↦ hij (Subtype.ext (hr i.2 j.2 h))
  refine ⟨t, hts, by simpa using horth.linearIndependent.fintype_card_le_finrank, hl, hr, ?_⟩
  intro i his
  by_contra! h
  have hnot : i ∉ t := by intro ht; exact (h i ht).1 rfl
  have hnot' : i ∉ (t : Set α) := hnot
  have hb' : insert i t ∈ B := by
    refine (hmem _).mpr ⟨Finset.insert_subset his hts, ?_⟩
    rw [Finset.coe_insert, Set.injOn_insert hnot', Set.injOn_insert hnot']
    exact ⟨⟨hl, fun ⟨j,hj,heq⟩ ↦ (h _ hj).1 heq.symm⟩,
           ⟨hr, fun ⟨j,hj,heq⟩ ↦ (h _ hj).2 heq.symm⟩⟩
  have hgt := hmax _ hb'
  simp [Finset.card_insert_of_notMem hnot] at hgt

/-- At most `finrank` left and `finrank` right coordinates suffice. -/
theorem exists_cover (s : Finset α) (left : α → β) (right : α → γ) (w : α → E)
    (unit : ∀ i ∈ s, ‖w i‖ = 1)
    (orth : ∀ i ∈ s, ∀ j ∈ s, left i ≠ left j → right i ≠ right j →
      inner ℝ (w i) (w j) = 0) :
    ∃ (L : Finset β) (R : Finset γ), L.card ≤ finrank ℝ E ∧ R.card ≤ finrank ℝ E ∧
      ∀ i ∈ s, left i ∈ L ∨ right i ∈ R := by
  classical
  obtain ⟨t, -, hcard, -, -, h⟩ := exists_matching s left right w unit orth
  refine ⟨t.image left, t.image right, (card_image_le).trans hcard,
    (card_image_le).trans hcard, ?_⟩
  intro i hi
  obtain ⟨j,hj,hj'|hj'⟩ := h i hi
  · exact Or.inl (mem_image.mpr ⟨j,hj,hj'.symm⟩)
  · exact Or.inr (mem_image.mpr ⟨j,hj,hj'.symm⟩)

end Erdos1083.HopfCover
