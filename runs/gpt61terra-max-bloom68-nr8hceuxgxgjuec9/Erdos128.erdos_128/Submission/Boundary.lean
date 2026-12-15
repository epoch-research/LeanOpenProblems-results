import FormalConjecturesUtil

/-!
# Boundary checks for Erdős 128

The actual statement in `Spec.lean` uses `2 * S.ncard + 1 ≥ n`, so it
quantifies over sets of at least `⌊n / 2⌋` vertices.  This is stronger than
using `2 * S.ncard ≥ n`, which means at least `⌈n / 2⌉` vertices.

The 5-cycle disproves the latter, prose-style variant, but is *not* a
counterexample to the actual statement.  Nothing in this file imports or
uses either admitted theorem in `Spec.lean`.
-/

namespace Erdos128Boundary

/-- The hypothesis occurring in the actual Lean statement. -/
def FloorHalfDense {V : Type} [Fintype V] (G : SimpleGraph V) : Prop :=
  ∀ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V →
    50 * (G.induce S).edgeSet.ncard > Fintype.card V ^ 2

/-- The literal ceiling-half version of the prose hypothesis. -/
def CeilHalfDense {V : Type} [Fintype V] (G : SimpleGraph V) : Prop :=
  ∀ S : Set V, 2 * S.ncard ≥ Fintype.card V →
    50 * (G.induce S).edgeSet.ncard > Fintype.card V ^ 2

theorem floor_implies_ceil {V : Type} [Fintype V] (G : SimpleGraph V)
    (h : FloorHalfDense G) : CeilHalfDense G := by
  intro S hs
  apply h S
  omega

/-- For at most three vertices the actual hypothesis already fails, even
without assuming that the graph is triangle-free. -/
theorem no_floor_hypothesis_card_le_three {V : Type} [Fintype V] (G : SimpleGraph V)
    (hcard : Fintype.card V ≤ 3) : ¬ FloorHalfDense G := by
  classical
  intro hdense
  by_cases hle : Fintype.card V ≤ 1
  · have h := hdense ∅ (by simpa using hle)
    have hz : G.induce (∅ : Set V) = ⊥ := Subsingleton.elim _ _
    simp [hz] at h
  · have hp : 0 < Fintype.card V := by omega
    have : Nonempty V := Fintype.card_pos_iff.mp hp
    obtain ⟨v⟩ := this
    have h := hdense {v} (by simpa using hcard)
    have hz : G.induce ({v} : Set V) = ⊥ := Subsingleton.elim _ _
    simp [hz] at h

/-- At most five vertices: the hypothesis forces every distinct pair to be
adjacent, hence the graph is complete. -/
theorem floor_dense_le_five_complete {V : Type} [Fintype V] (G : SimpleGraph V)
    (hcard : Fintype.card V ≤ 5) (hdense : FloorHalfDense G) : G = ⊤ := by
  classical
  rw [SimpleGraph.eq_top_iff_forall_ne_adj]
  intro a b hab
  let s : Set V := {a, b}
  have hs : 2 * s.ncard + 1 ≥ Fintype.card V := by
    dsimp [s]
    rw [Set.ncard_pair hab]
    omega
  have h := hdense s hs
  by_contra hnot
  have hz : G.induce s = ⊥ := by
    rw [SimpleGraph.eq_bot_iff_forall_not_adj]
    intro u v huv
    obtain ⟨u, hu⟩ := u
    obtain ⟨v, hv⟩ := v
    simp only [s, Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact G.irrefl huv
    · exact hnot huv
    · exact hnot huv.symm
    · exact G.irrefl huv
  simp [hz] at h

/-- The actual statement is valid for all graphs with at most five vertices. -/
theorem statement_for_card_le_five {V : Type} [Fintype V] (G : SimpleGraph V)
    (hcard : Fintype.card V ≤ 5) : FloorHalfDense G → ¬ G.CliqueFree 3 := by
  classical
  intro hdense hfree
  by_cases hsmall : Fintype.card V ≤ 3
  · exact no_floor_hypothesis_card_le_three G hsmall hdense
  · have htop : G = ⊤ := floor_dense_le_five_complete G hcard hdense
    have hle : 3 ≤ (Finset.univ : Finset V).card := by
      simp only [Finset.card_univ]
      omega
    obtain ⟨s, _, hs⟩ := Finset.exists_subset_card_eq hle
    have hclique : G.IsNClique 3 s := by
      rw [SimpleGraph.isNClique_iff]
      exact ⟨by rw [htop]; simp, hs⟩
    exact hfree s hclique

/-- Since the vertex type is finite, the induced graph's edge set is finite
as well; `Set.ncard` cannot take its infinite-set junk value here. -/
theorem induced_edge_set_finite {V : Type} [Fintype V] (G : SimpleGraph V) (S : Set V) :
    (G.induce S).edgeSet.Finite := by
  classical
  exact Set.toFinite _

/-- Count induced edges using an ordinary finite filter on the original edge
set.  This is useful for concrete computations without enumerating quotient
edges over a subtype of the vertices. -/
theorem induced_edges_as_filter {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (s : Finset V) :
    (G.induce (s : Set V)).edgeSet.ncard =
      {e ∈ G.edgeFinset | e.toFinset ⊆ s}.card := by
  rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset,
    SimpleGraph.card_filter_edgeFinset_toFinset_subset]

theorem five_cycle_triangle_free : (SimpleGraph.cycleGraph 5).CliqueFree 3 := by
  apply SimpleGraph.cliqueFinset_eq_empty_iff.mp
  decide

/-- Every set of at least three vertices in the 5-cycle spans an edge. -/
theorem five_cycle_ceil_half : CeilHalfDense (SimpleGraph.cycleGraph 5) := by
  have hfinite : ∀ s : Finset (Fin 5), 2 * s.card ≥ 5 →
      50 * {e ∈ (SimpleGraph.cycleGraph 5).edgeFinset | e.toFinset ⊆ s}.card > 5 ^ 2 := by
    decide
  classical
  intro S hS
  let s := S.toFinset
  have hEq : (s : Set (Fin 5)) = S := Set.coe_toFinset S
  rw [← hEq] at hS ⊢
  rw [Set.ncard_coe_finset] at hS
  rw [induced_edges_as_filter]
  simpa using hfinite s (by simpa using hS)

/-- The nonadjacent pair `{0, 2}` makes the 5-cycle fail the hypothesis
actually present in `Spec.lean`. -/
theorem five_cycle_not_floor_half : ¬ FloorHalfDense (SimpleGraph.cycleGraph 5) := by
  intro hdense
  let s : Finset (Fin 5) := {0, 2}
  have hsize : 2 * (s : Set (Fin 5)).ncard + 1 ≥ Fintype.card (Fin 5) := by
    rw [Set.ncard_coe_finset]
    dsimp [s]
    decide
  have h := hdense (s : Set (Fin 5)) hsize
  rw [induced_edges_as_filter] at h
  have he : {e ∈ (SimpleGraph.cycleGraph 5).edgeFinset | e.toFinset ⊆ s}.card = 0 := by
    dsimp [s]
    decide
  rw [he] at h
  simp at h

/-- The ceiling-half formulation is false, independently of the original
floor-half statement. -/
theorem ceil_half_statement_false :
    ¬ (∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      (∀ S : Set V, 2 * S.ncard ≥ Fintype.card V →
        50 * (G.induce S).edgeSet.ncard > Fintype.card V ^ 2) → ¬ G.CliqueFree 3) := by
  intro h
  exact (h (Fin 5) (SimpleGraph.cycleGraph 5) five_cycle_ceil_half) five_cycle_triangle_free

end Erdos128Boundary
