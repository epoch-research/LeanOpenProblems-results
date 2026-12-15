import FormalConjecturesUtil

/-!
# Shifting a uniform family without increasing its matching number

For each transposition, move an edge to its lower partner only when that partner
is missing. If a matching uses a new edge, the same transposition on the entire
matching brings all its edges back to the original family.
-/

namespace Erdos1020

open Finset

section

variable {n k : ℕ} {G : Finset (Finset (Fin n))} {e : Finset (Fin n)} {x y : Fin n}

private def flipEdge (x y : Fin n) (e : Finset (Fin n)) : Finset (Fin n) :=
  e.map (Equiv.swap x y).toEmbedding

private lemma flipEdge_twice (x y : Fin n) (e : Finset (Fin n)) :
    flipEdge x y (flipEdge x y e) = e := by
  ext z
  simp only [flipEdge, mem_map_equiv, Equiv.symm_swap, Equiv.swap_apply_self]

private lemma flipEdge_fixed (hx : x ∉ e) (hy : y ∉ e) : flipEdge x y e = e := by
  apply map_eq_of_subset
  intro z hz
  obtain ⟨a, ha, rfl⟩ := mem_map.mp hz
  change Equiv.swap x y a ∈ e
  rwa [Equiv.swap_apply_of_ne_of_ne (ne_of_mem_of_not_mem ha hx) (ne_of_mem_of_not_mem ha hy)]

private lemma flipEdge_eq (hx : x ∈ e) (hy : y ∉ e) :
    flipEdge x y e = insert y (e.erase x) := by
  have hfix := flipEdge_fixed (notMem_erase x e) (notMem_mono (erase_subset x e) hy)
  unfold flipEdge at hfix ⊢
  conv_lhs => rw [← insert_erase hx]
  rw [map_insert, hfix, Equiv.toEmbedding_apply, Equiv.swap_apply_left]

private def shiftEdge (G : Finset (Finset (Fin n))) (x y : Fin n) (e : Finset (Fin n)) :
    Finset (Fin n) :=
  if x ∈ e ∧ y ∉ e ∧ flipEdge x y e ∉ G then flipEdge x y e else e

private lemma shiftEdge_card (G : Finset (Finset (Fin n))) (x y : Fin n) (e : Finset (Fin n)) :
    (shiftEdge G x y e).card = e.card := by
  unfold shiftEdge
  split
  · exact card_map _
  · rfl

private lemma shiftEdge_injOn (G : Finset (Finset (Fin n))) (x y : Fin n) :
    Set.InjOn (shiftEdge G x y) ↑G := by
  intro a ha b hb hab
  rw [mem_coe] at ha hb
  unfold shiftEdge at hab
  split_ifs at hab with h₁ h₂ h₃
  · exact map_inj.mp hab
  · exact (h₁.2.2 (hab.symm ▸ hb)).elim
  · exact (h₃.2.2 (hab ▸ ha)).elim
  · exact hab

/-- A retained edge avoiding `y` has its partner in `G`; every new edge
contains `y` and has its partner in `G`. -/
private lemma shifted_cases (he : e ∈ G.image (shiftEdge G x y)) :
    (e ∈ G ∧ (y ∈ e ∨ flipEdge x y e ∈ G)) ∨ (flipEdge x y e ∈ G ∧ y ∈ e) := by
  obtain ⟨a, ha, rfl⟩ := mem_image.mp he
  unfold shiftEdge
  split_ifs with h
  · right
    rw [flipEdge_twice, flipEdge_eq h.1 h.2.1]
    exact ⟨ha, mem_insert_self _ _⟩
  · refine Or.inl ⟨ha, ?_⟩
    by_cases hy : y ∈ a
    · exact Or.inl hy
    right
    by_cases hx : x ∈ a
    · by_contra hn
      exact h ⟨hx, hy, hn⟩
    rwa [flipEdge_fixed hx hy]

private lemma shift_no_matching (x y : Fin n)
    (hm : ¬ ∃ g : Fin k → Finset (Fin n), (∀ i, g i ∈ G) ∧
      Pairwise (fun i j ↦ Disjoint (g i) (g j))) :
    ¬ ∃ g : Fin k → Finset (Fin n), (∀ i, g i ∈ G.image (shiftEdge G x y)) ∧
      Pairwise (fun i j ↦ Disjoint (g i) (g j)) := by
  rintro ⟨g, hg, hd⟩
  by_cases hold : ∀ i, g i ∈ G
  · exact hm ⟨g, hold, hd⟩
  obtain ⟨i, hi⟩ := not_forall.mp hold
  have hy : y ∈ g i := ((shifted_cases (hg i)).resolve_left fun h ↦ hi h.1).2
  refine hm ⟨fun j ↦ flipEdge x y (g j), ?_, fun _ _ h ↦ (disjoint_map _).mpr (hd h)⟩
  intro j
  rcases shifted_cases (hg j) with h | h
  · have hij : i ≠ j := by
      rintro rfl
      exact hi h.1
    exact h.2.resolve_left (disjoint_left.mp (hd hij) hy)
  · exact h.1

private def edgeWeight (e : Finset (Fin n)) : ℕ := ∑ z ∈ e, z.val

private def familyWeight (G : Finset (Finset (Fin n))) : ℕ := ∑ e ∈ G, edgeWeight e

private lemma flipEdge_weight_lt (hyx : y < x) (hx : x ∈ e) (hy : y ∉ e) :
    edgeWeight (flipEdge x y e) < edgeWeight e := by
  unfold edgeWeight
  rw [flipEdge_eq hx hy, sum_insert (notMem_mono (erase_subset x e) hy),
    ← add_sum_erase e Fin.val hx]
  exact Nat.add_lt_add_right (Fin.lt_def.mp hyx) _

private lemma shift_weight_lt (he : e ∈ G) (hx : x ∈ e) (hyx : y < x) (hy : y ∉ e)
    (hn : insert y (e.erase x) ∉ G) :
    familyWeight (G.image (shiftEdge G x y)) < familyWeight G := by
  unfold familyWeight
  rw [sum_image (shiftEdge_injOn G x y)]
  apply sum_lt_sum
  · intro a _
    unfold shiftEdge
    split_ifs with h
    · exact (flipEdge_weight_lt hyx h.1 h.2.1).le
    · exact le_rfl
  · refine ⟨e, he, ?_⟩
    have hn' : flipEdge x y e ∉ G := by rwa [flipEdge_eq hx hy]
    rw [shiftEdge, if_pos ⟨hx, hy, hn'⟩]
    exact flipEdge_weight_lt hyx hx hy

end

/-- A uniform family with no matching of size `k` has a shifted counterpart
of equal size, still with no matching of size `k`. -/
theorem shiftEx {n r k : ℕ} {F : Finset (Finset (Fin n))} (hF : ∀ e ∈ F, e.card = r)
    (hm : ¬ ∃ g : Fin k → Finset (Fin n), (∀ i, g i ∈ F) ∧
      Pairwise (fun i j ↦ Disjoint (g i) (g j))) :
    ∃ G : Finset (Finset (Fin n)), G.card = F.card ∧ (∀ e ∈ G, e.card = r) ∧
      (¬ ∃ g : Fin k → Finset (Fin n), (∀ i, g i ∈ G) ∧
        Pairwise (fun i j ↦ Disjoint (g i) (g j))) ∧
      ∀ e ∈ G, ∀ x ∈ e, ∀ y : Fin n, y < x → y ∉ e → insert y (e.erase x) ∈ G := by
  let S : Set (Finset (Finset (Fin n))) := {G | G.card = F.card ∧ (∀ e ∈ G, e.card = r) ∧
    ¬ ∃ g : Fin k → Finset (Fin n), (∀ i, g i ∈ G) ∧ Pairwise (fun i j ↦ Disjoint (g i) (g j))}
  obtain ⟨G, ⟨hc, hu, hnm⟩, hmin⟩ :=
    (measure familyWeight).wf.has_min S ⟨F, rfl, hF, hm⟩
  refine ⟨G, hc, hu, hnm, ?_⟩
  intro e he x hx y hyx hy
  by_contra hn
  apply hmin (G.image (shiftEdge G x y)) ?_ (shift_weight_lt he hx hyx hy hn)
  refine ⟨(card_image_of_injOn (shiftEdge_injOn G x y)).trans hc, ?_,
    shift_no_matching x y hnm⟩
  intro a ha
  obtain ⟨b, hb, rfl⟩ := mem_image.mp ha
  exact (shiftEdge_card G x y b).trans (hu b hb)

end Erdos1020
