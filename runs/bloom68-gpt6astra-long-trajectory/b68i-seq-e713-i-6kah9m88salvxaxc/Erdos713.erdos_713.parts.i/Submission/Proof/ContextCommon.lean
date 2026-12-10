import Submission.Proof.ContextMoments

/-! Genuine components of the actual common neighborhoods. -/

open Finset
open scoped BigOperators

namespace ActualContext

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (J H : SimpleGraph V) [DecidableRel J.Adj] [DecidableRel H.Adj]

/-- The actual piece represented by a pair of local components. -/
def piece (p : Finset V × Finset V) : Finset V := p.1 ∩ p.2

theorem pairPart_nonempty {u v : V} {p : Finset V × Finset V}
    (hp : p ∈ pairParts J H u v) : (piece p).Nonempty :=
  Finset.card_pos.mp ((mem_pairParts _ _ _ _ _).mp hp).2.2

theorem pairPart_subset {u v : V} {p : Finset V × Finset V}
    (hp : p ∈ pairParts J H u v) : piece p ⊆ commonNeighbors J u v := by
  intro x hx
  obtain ⟨hp1, hp2, _⟩ := (mem_pairParts _ _ _ _ _).mp hp
  exact Finset.mem_inter.mpr ⟨parts_subset_neighbors hp1 (Finset.mem_inter.mp hx).1,
    parts_subset_neighbors hp2 (Finset.mem_inter.mp hx).2⟩

theorem pairParts_eq_of_shared (h : LocallyClustered J H) {u v x : V}
    {p q : Finset V × Finset V} (hp : p ∈ pairParts J H u v)
    (hq : q ∈ pairParts J H u v) (hxp : x ∈ piece p) (hxq : x ∈ piece q) : p = q := by
  obtain ⟨hp1, hp2, _⟩ := (mem_pairParts _ _ _ _ _).mp hp
  obtain ⟨hq1, hq2, _⟩ := (mem_pairParts _ _ _ _ _).mp hq
  obtain ⟨hxp1, hxp2⟩ := Finset.mem_inter.mp hxp
  obtain ⟨hxq1, hxq2⟩ := Finset.mem_inter.mp hxq
  exact Prod.ext ((part_eq_cell h hp1 hxp1).trans (part_eq_cell h hq1 hxq1).symm)
    ((part_eq_cell h hp2 hxp2).trans (part_eq_cell h hq2 hxq2).symm)

theorem pairParts_disjoint (h : LocallyClustered J H) (u v : V) :
    (pairParts J H u v : Set (Finset V × Finset V)).PairwiseDisjoint piece := by
  intro p hp q hq hpq
  exact Finset.disjoint_left.mpr fun x hxp hxq =>
    hpq (pairParts_eq_of_shared J H h hp hq hxp hxq)

theorem pairParts_cover (u v : V) :
    (pairParts J H u v).biUnion piece = commonNeighbors J u v := by
  ext x
  simp only [Finset.mem_biUnion]
  constructor
  · rintro ⟨p, hp, hx⟩
    exact pairPart_subset J H hp hx
  · intro hx
    obtain ⟨hu, hv⟩ := (mem_commonNeighbors _ _ _ _).mp hx
    have hcu : cell J H u x ∈ parts J H u := (mem_parts _ _ _ _).mpr ⟨x, hu, rfl⟩
    have hcv : cell J H v x ∈ parts J H v := (mem_parts _ _ _ _).mpr ⟨x, hv, rfl⟩
    have hxp : x ∈ piece (cell J H u x, cell J H v x) :=
      Finset.mem_inter.mpr ⟨cell_self hu, cell_self hv⟩
    exact ⟨_, (mem_pairParts _ _ _ _ _).mpr ⟨hcu, hcv, Finset.card_pos.mpr ⟨x, hxp⟩⟩, hxp⟩

theorem codeg_eq_sum_pieces (h : LocallyClustered J H) (u v : V) :
    codeg J u v = ∑ p ∈ pairParts J H u v, (piece p).card := by
  rw [codeg, ← pairParts_cover J H u v, Finset.card_biUnion (pairParts_disjoint J H h u v)]

theorem k_le_codeg (h : LocallyClustered J H) (u v : V) :
    k J H u v ≤ codeg J u v := by
  rw [k, Finset.card_eq_sum_ones, codeg_eq_sum_pieces J H h]
  exact Finset.sum_le_sum fun p hp => Finset.card_pos.mpr (pairPart_nonempty J H hp)

theorem k_diag_le_degree (h : LocallyClustered J H) (u : V) :
    k J H u u ≤ J.degree u := by
  simpa [codeg, commonNeighbors] using k_le_codeg J H h u u

theorem piece_eq_common_cell (h : LocallyClustered J H) {u v x : V}
    {p : Finset V × Finset V} (hp : p ∈ pairParts J H u v) (hx : x ∈ piece p) :
    piece p = (commonNeighbors J u v).filter (Related H x) := by
  obtain ⟨hp1, hp2, _⟩ := (mem_pairParts _ _ _ _ _).mp hp
  obtain ⟨hx1, hx2⟩ := Finset.mem_inter.mp hx
  have he1 := part_eq_cell h hp1 hx1
  have he2 := part_eq_cell h hp2 hx2
  ext y
  simp only [piece, he1, he2, Finset.mem_inter, mem_cell, Finset.mem_filter,
    mem_commonNeighbors]
  tauto

theorem pairParts_not_related (h : LocallyClustered J H) {u v x y : V}
    {p q : Finset V × Finset V} (hp : p ∈ pairParts J H u v)
    (hq : q ∈ pairParts J H u v) (hpq : p ≠ q) (hx : x ∈ piece p) (hy : y ∈ piece q) :
    ¬ Related H x y := by
  intro hxy
  have hyp : y ∈ piece p := by
    rw [piece_eq_common_cell J H h hp hx]
    exact Finset.mem_filter.mpr ⟨pairPart_subset J H hq hy, hxy⟩
  exact hpq (pairParts_eq_of_shared J H h hp hq hyp hy)

/-- Every nonempty intersection is an entire common-neighborhood component. -/
theorem piece_reachable_iff (h : LocallyClustered J H) {u v x : V}
    {p : Finset V × Finset V} (hp : p ∈ pairParts J H u v) (hx : x ∈ piece p)
    (y : V) : y ∈ piece p ↔ ∃ hy : y ∈ commonNeighbors J u v,
      (H.induce (commonNeighbors J u v : Set V)).Reachable
        ⟨x, pairPart_subset J H hp hx⟩ ⟨y, hy⟩ := by
  rw [piece_eq_common_cell J H h hp hx]
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hy, hxy⟩
    refine ⟨hy, ?_⟩
    rcases hxy with he | ha
    · subst y
      exact SimpleGraph.Reachable.refl _
    · exact SimpleGraph.Adj.reachable (G := H.induce (commonNeighbors J u v : Set V)) ha
  · rintro ⟨hy, ⟨w⟩⟩
    refine ⟨hy, ?_⟩
    have hr : ∀ (a b : (commonNeighbors J u v : Set V)),
        (H.induce (commonNeighbors J u v : Set V)).Walk a b → Related H a.val b.val := by
      intro a b w
      induction w with
      | nil => exact related_refl H _
      | @cons a b c hab w ih =>
        exact h u a.val b.val c.val
          ((mem_commonNeighbors _ _ _ _).mp a.property).1
          ((mem_commonNeighbors _ _ _ _).mp b.property).1
          ((mem_commonNeighbors _ _ _ _).mp c.property).1 (Or.inr hab) ih
    exact hr _ _ w

end ActualContext
