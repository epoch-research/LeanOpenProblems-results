import Submission.ReservoirMarking

/-!
# Orientations of actual host edges

Every undirected edge is used once. A specified Boolean bipartition gives the
orientation from `true` to `false`; swapping the Boolean colours gives the
other orientation. This file also provides exact finite reindexing of oriented
edge sums, used to identify the block law with ordinary source probabilities.
-/

noncomputable section
open scoped Classical

namespace Erdos571.Reservoir

open Finset SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

namespace EdgeOrientation

/-- An ordered pair has the direction recorded for its undirected edge. -/
def Compatible (o : EdgeOrientation G) (x y : V) : Prop :=
  ∃ e : G.edgeSet, o.anchor e = x ∧ o.port e = y

theorem eq_of_endpoints (o : EdgeOrientation G) {e e' : G.edgeSet}
    (ha : o.anchor e = o.anchor e') (hp : o.port e = o.port e') : e = e' := by
  apply Subtype.ext
  rw [← o.edge_eq, ← o.edge_eq, ha, hp]

/-- Reindex the edges with a fixed anchor by their physical ports. -/
theorem sum_ports [Fintype V] (o : EdgeOrientation G) (x : V) (f : V → ℝ) :
    (∑ e : G.edgeSet, if o.anchor e = x then f (o.port e) else 0) =
      ∑ y : V, if o.Compatible x y then f y else 0 := by
  have hpoint (y : V) :
      (if o.Compatible x y then f y else 0) =
        ∑ e : G.edgeSet, if o.anchor e = x ∧ o.port e = y then f (o.port e) else 0 := by
    by_cases h : o.Compatible x y
    · obtain ⟨e₀, ha, hp⟩ := h
      have heq (e : G.edgeSet) : (o.anchor e = x ∧ o.port e = y) ↔ e = e₀ := by
        constructor
        · rintro ⟨ha', hp'⟩
          exact o.eq_of_endpoints (ha'.trans ha.symm) (hp'.trans hp.symm)
        · rintro rfl
          exact ⟨ha, hp⟩
      simp_rw [heq]
      simp [show o.Compatible x y from ⟨e₀, ha, hp⟩, hp]
    · have hn (e : G.edgeSet) : ¬ (o.anchor e = x ∧ o.port e = y) :=
        fun he => h ⟨e, he⟩
      simp [h, hn]
  simp_rw [hpoint]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  by_cases ha : o.anchor e = x <;> simp [ha]

/-- A bipartition supplies exactly one representative with its anchor in `true`. -/
theorem exists_bipartite_endpoints (side : V → Bool)
    (hside : ∀ ⦃x y⦄, G.Adj x y → side x ≠ side y) (e : G.edgeSet) :
    ∃ z : V × V, s(z.1, z.2) = e.val ∧ side z.1 = true ∧ side z.2 = false := by
  rcases e with ⟨⟨x, y⟩, hxy⟩
  have hn := hside hxy
  cases hx : side x <;> cases hy : side y
  · exact (hn (hx.trans hy.symm)).elim
  · exact ⟨(y, x), Sym2.eq_swap, hy, hx⟩
  · exact ⟨(x, y), rfl, hx, hy⟩
  · exact (hn (hx.trans hy.symm)).elim

/-- The specified bipartite host orientation, using actual undirected edges. -/
def ofBipartition (side : V → Bool)
    (hside : ∀ ⦃x y⦄, G.Adj x y → side x ≠ side y) : EdgeOrientation G where
  anchor e := (Classical.choose (exists_bipartite_endpoints side hside e)).1
  port e := (Classical.choose (exists_bipartite_endpoints side hside e)).2
  edge_eq e := (Classical.choose_spec (exists_bipartite_endpoints side hside e)).1

theorem ofBipartition_anchor (side : V → Bool)
    (hside : ∀ ⦃x y⦄, G.Adj x y → side x ≠ side y) (e : G.edgeSet) :
    side ((ofBipartition side hside).anchor e) = true :=
  (Classical.choose_spec (exists_bipartite_endpoints side hside e)).2.1

theorem ofBipartition_port (side : V → Bool)
    (hside : ∀ ⦃x y⦄, G.Adj x y → side x ≠ side y) (e : G.edgeSet) :
    side ((ofBipartition side hside).port e) = false :=
  (Classical.choose_spec (exists_bipartite_endpoints side hside e)).2.2

/-- Edges out of the prescribed anchor colour have precisely the stored direction. -/
theorem compatible_ofBipartition_iff (side : V → Bool)
    (hside : ∀ ⦃x y⦄, G.Adj x y → side x ≠ side y) (x y : V) :
    (ofBipartition side hside).Compatible x y ↔ G.Adj x y ∧ side x = true := by
  let o := ofBipartition side hside
  constructor
  · rintro ⟨e, rfl, rfl⟩
    exact ⟨o.adj e, ofBipartition_anchor side hside e⟩
  · rintro ⟨hxy, hx⟩
    let e : G.edgeSet := ⟨s(x, y), hxy⟩
    have he : s(o.anchor e, o.port e) = s(x, y) := o.edge_eq e
    rcases Sym2.eq_iff.mp he with he | he
    · exact ⟨e, he⟩
    · have hp := ofBipartition_port side hside e
      change side (o.port e) = false at hp
      rw [he.2, hx] at hp
      cases hp

end EdgeOrientation

end Erdos571.Reservoir
