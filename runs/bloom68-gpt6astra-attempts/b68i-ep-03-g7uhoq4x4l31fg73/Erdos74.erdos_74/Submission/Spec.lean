import FormalConjecturesUtil
import Submission.SubgraphBounds

/-!
# Erdős Problem 74

*Reference:* [erdosproblems.com/74](https://www.erdosproblems.com/74)
-/

open Filter SimpleGraph

open scoped Topology Real

namespace Erdos74

open Erdos74

universe u
variable {V : Type u}

/--
For a given subgraph `A`, this is the set of all numbers `k` such that `A` can be made
bipartite by deleting `k` edges.
-/
def SimpleGraph.edgeDistancesToBipartite {G : SimpleGraph V} (A : G.Subgraph) : Set ℕ :=
  { (E.ncard) | (E : Set (Sym2 V)) (_ : E ⊆ A.edgeSet) (_ : IsBipartite (A.deleteEdges E).coe)}

/--
The minimum number of edges that must be deleted from a subgraph `A` to make it bipartite.
-/
noncomputable def SimpleGraph.minEdgeDistToBipartite {G : SimpleGraph V} (A : G.Subgraph) : ℕ :=
  sInf <| SimpleGraph.edgeDistancesToBipartite A

/--
For a graph `G` and a number `n`, this is the set of `minEdgeDistToBipartite A` for all
induced subgraphs `A` of `G` on `n` vertices.
-/
def SimpleGraph.subgraphEdgeDistsToBipartite (G : SimpleGraph V) (n : ℕ) : Set ℕ :=
  { (SimpleGraph.minEdgeDistToBipartite A) |
    (A : Subgraph G) (_ : A.verts.ncard = n) (_ : A.verts.Finite) }

/--
For a given graph $G$ and size $n$, this defines the smallest number $k$
such that any subgraph of $G$ on $n$ vertices can be made bipartite by deleting
at most $k$ edges.

This value is optimal because it is the maximum of `minEdgeDistToBipartite` taken
over all $n$-vertex subgraphs. This means there exists at least one $n$-vertex
subgraph that requires exactly this many edge deletions.
This is Definition 3.1 in [EHS82].

[EHS82] Erdős, P. and Hajnal, A. and Szemerédi, E.,
  *On almost bipartite large chromatic graphs* Theory and practice of combinatorics (1982), 117-123.
-/
noncomputable def SimpleGraph.maxSubgraphEdgeDistToBipartite
    (G : SimpleGraph V) (n : ℕ) : ℕ := sSup <| SimpleGraph.subgraphEdgeDistsToBipartite G n


/-- The set of admissible edge-deletion counts is nonempty. -/
lemma edgeDistancesToBipartite_nonempty {G : SimpleGraph V} (A : G.Subgraph) :
    (SimpleGraph.edgeDistancesToBipartite A).Nonempty := by
  refine ⟨A.edgeSet.ncard, ?_⟩
  exact ⟨A.edgeSet, Set.Subset.rfl,
    Erdos74Counterexample.subgraph_colorable_delete_all A, rfl⟩

/-- The minimum is bounded by deleting all edges. -/
lemma minEdgeDistToBipartite_le_edges {G : SimpleGraph V} (A : G.Subgraph) :
    SimpleGraph.minEdgeDistToBipartite A ≤ A.edgeSet.ncard := by
  apply Nat.sInf_le
  exact ⟨A.edgeSet, Set.Subset.rfl,
    Erdos74Counterexample.subgraph_colorable_delete_all A, rfl⟩

/-- At any fixed finite order, the set of bipartization distances is bounded. -/
lemma subgraphEdgeDistsToBipartite_bddAbove (G : SimpleGraph V) (n : ℕ) :
    BddAbove (SimpleGraph.subgraphEdgeDistsToBipartite G n) := by
  refine ⟨n ^ 2, ?_⟩
  rintro k ⟨A, hcard, hfinite, rfl⟩
  have h := (minEdgeDistToBipartite_le_edges A).trans
    (Erdos74Counterexample.subgraph_edges_finite_and_bound A hfinite).2
  simpa only [hcard] using h

/-- A bound on the profile supplies an actual finite deleting set for every finite subgraph. -/
lemma deletions_of_profile_bound (G : SimpleGraph V) (f : ℕ → ℕ)
    (hG : ∀ n, G.maxSubgraphEdgeDistToBipartite n ≤ f n)
    (A : G.Subgraph) (hA : A.verts.Finite) :
    ∃ E : Set (Sym2 V), E ⊆ A.edgeSet ∧ E.Finite ∧
      E.ncard ≤ f A.verts.ncard ∧ (A.deleteEdges E).coe.Colorable 2 := by
  have hle : SimpleGraph.minEdgeDistToBipartite A ≤ f A.verts.ncard := by
    apply le_trans _ (hG A.verts.ncard)
    exact le_csSup (subgraphEdgeDistsToBipartite_bddAbove G A.verts.ncard)
      ⟨A, rfl, hA, rfl⟩
  have hmem := Nat.sInf_mem (edgeDistancesToBipartite_nonempty A)
  obtain ⟨E, hEA, hcolor, hcard⟩ := hmem
  refine ⟨E, hEA, (Erdos74Counterexample.subgraph_edges_finite_and_bound A hA).1.subset hEA,
    ?_, hcolor⟩
  change E.ncard = SimpleGraph.minEdgeDistToBipartite A at hcard
  exact hcard ▸ hle

/--
Let $f(n)\to \infty$ possibly very slowly.
Is there a graph of infinite chromatic number such that every finite subgraph on $n$
vertices can be made bipartite by deleting at most $f(n)$ edges?
-/
theorem erdos_74 : ∀ f : ℕ → ℕ, Tendsto f atTop atTop →
    (∃ (V : Type u) (G : SimpleGraph V), G.chromaticNumber = ⊤ ∧
    ∀ n, G.maxSubgraphEdgeDistToBipartite n ≤ f n) := by
  sorry

-- TODO(firsching): add the remaining statements/comments

end Erdos74

theorem Erdos74.erdos_74.disproof : ¬ (type_of% @Erdos74.erdos_74) := by
  intro h
  obtain ⟨V, G, hchromatic, hprofile⟩ :=
    h Erdos74Counterexample.budget Erdos74Counterexample.budget_tendsto
  have hcolor : G.Colorable 3 :=
    Erdos74Counterexample.colorable_three_of_subgraph_deletions G
      (Erdos74.deletions_of_profile_bound G Erdos74Counterexample.budget hprofile)
  exact (SimpleGraph.chromaticNumber_ne_top_iff_exists.mpr ⟨3, hcolor⟩) hchromatic
