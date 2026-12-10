import Submission.LowerGeometry

/-!
# The high-join bounds

For bounds `(u,d,g)` on cups, caps and polygons, a high join has crossing
bounds `uL + 1`, `1 + dR`, and `uL + dR`, respectively. The bounds for
subsets lying in one child must also be retained.
-/

open EuclideanGeometry

namespace Erdos107.Lower

noncomputable section

lemma High.disjoint {l r : Finset ℝ²} (h : High l r) : Disjoint l r :=
  Finset.disjoint_left.mpr fun _ ha hb => (h.order ha hb).false

lemma High.regular {l r : Finset ℝ²} (h : High l r) (hl : Regular l) (hr : Regular r) :
    Regular (l ∪ r) := by
  constructor
  · intro a ha b hb hab
    rcases Finset.mem_union.mp ha with ha | ha <;> rcases Finset.mem_union.mp hb with hb | hb
    · exact hl.xInj ha hb hab
    · exact ((h.order ha hb).ne hab).elim
    · exact ((h.order hb ha).ne hab.symm).elim
    · exact hr.xInj ha hb hab
  · intro a ha b hb c hc hab hbc
    rcases Finset.mem_union.mp ha with ha | ha <;> rcases Finset.mem_union.mp hb with hb | hb <;>
      rcases Finset.mem_union.mp hc with hc | hc <;> first
      | exact hl.nonflat ha hb hc hab hbc
      | exact hr.nonflat ha hb hc hab hbc
      | exact (h.up ha hb hc hab).ne'
      | exact (h.down ha hb hc hbc).ne
      | exact ((h.order hb ha).asymm hab).elim
      | exact ((h.order hc hb).asymm hbc).elim

private lemma card_le_one_of_no_pair {s : Finset ℝ²} (hs : Regular s)
    (h : ∀ ⦃a⦄, a ∈ s → ∀ ⦃b⦄, b ∈ s → ¬a 0 < b 0) : s.card ≤ 1 :=
  Finset.card_le_one_iff.mpr fun ha hb =>
    hs.xInj ha hb (le_antisymm (le_of_not_gt (h hb ha)) (le_of_not_gt (h ha hb)))

/-- A crossing cup uses at most one point on the right. -/
lemma High.right_card_of_cup {l r : Finset ℝ²} (h : High l r) (hl : l.Nonempty) (hr : Regular r)
    (hc : Cup (l ∪ r)) : r.card ≤ 1 := by
  obtain ⟨a, ha⟩ := hl
  apply card_le_one_of_no_pair hr
  intro b hb c hc' hbc
  exact (h.down ha hb hc' hbc).not_gt (hc (Finset.mem_union_left r ha)
    (Finset.mem_union_right l hb) (Finset.mem_union_right l hc') (h.order ha hb) hbc)

/-- A crossing cap uses at most one point on the left. -/
lemma High.left_card_of_cap {l r : Finset ℝ²} (h : High l r) (hl : Regular l) (hr : r.Nonempty)
    (hc : Cap (l ∪ r)) : l.card ≤ 1 := by
  obtain ⟨c, hc'⟩ := hr
  apply card_le_one_of_no_pair hl
  intro a ha b hb hab
  exact (h.up ha hb hc' hab).not_gt (hc (Finset.mem_union_left r ha)
    (Finset.mem_union_left r hb) (Finset.mem_union_right l hc') hab (h.order hb hc'))

/-- Inclusive size bounds for all subsets of a regular configuration. -/
structure Bounds (s : Finset ℝ²) (u d g : ℕ) : Prop where
  regular : Regular s
  sizes : ∀ t ⊆ s, (Cup t → t.card ≤ u) ∧ (Cap t → t.card ≤ d) ∧ (TriangleFree t → t.card ≤ g)

lemma Bounds.weaken {s : Finset ℝ²} {u d g u' d' g' : ℕ} (hs : Bounds s u d g)
    (hu : u ≤ u') (hd : d ≤ d') (hg : g ≤ g') : Bounds s u' d' g' := by
  refine ⟨hs.regular, ?_⟩
  intro t ht
  obtain ⟨a, b, c⟩ := hs.sizes t ht
  exact ⟨fun h => (a h).trans hu, fun h => (b h).trans hd, fun h => (c h).trans hg⟩

private lemma split_subset {s l r : Finset ℝ²} (ht : s ⊆ l ∪ r) :
    ∃ a ⊆ l, ∃ b ⊆ r, s = a ∪ b := by
  refine ⟨s ∩ l, Finset.inter_subset_right, s ∩ r, Finset.inter_subset_right, ?_⟩
  ext x
  simp only [Finset.mem_union, Finset.mem_inter]
  exact ⟨fun hx => (Finset.mem_union.mp (ht hx)).elim (fun hl => Or.inl ⟨hx, hl⟩)
    (fun hr => Or.inr ⟨hx, hr⟩), fun h => h.elim And.left And.left⟩

lemma bounds_union {l r : Finset ℝ²} {u d g u' d' g' : ℕ} (hl : Bounds l u d g)
    (hr : Bounds r u' d' g') (h : High l r) :
    Bounds (l ∪ r) (max (u + 1) u') (max d (d' + 1)) (max (max g g') (u + d')) := by
  refine ⟨h.regular hl.regular hr.regular, ?_⟩
  intro s hs
  obtain ⟨a, ha, b, hb, rfl⟩ := split_subset hs
  obtain ⟨au, ad, ag⟩ := hl.sizes a ha
  obtain ⟨bu, bd, bg⟩ := hr.sizes b hb
  rcases a.eq_empty_or_nonempty with rfl | an
  · simp only [Finset.empty_union]
    exact ⟨fun h => by have := bu h; omega, fun h => by have := bd h; omega,
      fun h => by have := bg h; omega⟩
  rcases b.eq_empty_or_nonempty with rfl | bn
  · simp only [Finset.union_empty]
    exact ⟨fun h => by have := au h; omega, fun h => by have := ad h; omega,
      fun h => by have := ag h; omega⟩
  have h' := h.mono ha hb
  have regA := hl.regular.mono ha
  have regB := hr.regular.mono hb
  have heq := Finset.card_union_of_disjoint h'.disjoint
  refine ⟨?_, ?_, ?_⟩
  · intro hc
    have := au (hc.mono (Finset.subset_union_left (s₂ := b)))
    have := h'.right_card_of_cup an regB hc
    omega
  · intro hc
    have := bd (hc.mono (Finset.subset_union_right (s₁ := a)))
    have := h'.left_card_of_cap regA bn hc
    omega
  · intro hf
    have := au (h'.left_cup regA bn hf)
    have := bd (h'.right_cap an regB hf)
    omega

end
end Erdos107.Lower
