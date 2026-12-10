import FormalConjecturesUtil
import Submission.Obstruction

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

/-- Deleting the entire edge set leaves a graph with a constant two-coloring. -/
private lemma all_edges_candidate {G : _root_.SimpleGraph V} (A : G.Subgraph) :
    A.edgeSet.ncard ∈ SimpleGraph.edgeDistancesToBipartite A := by
  refine ⟨A.edgeSet, Set.Subset.rfl, ?_, rfl⟩
  exact ⟨Coloring.mk (fun _ => 0) (fun h => (h.2 h.1).elim)⟩

/-- Every edge comes from an ordered pair of vertices of the subgraph. -/
private lemma finite_edges_and_bound {G : _root_.SimpleGraph V} (A : G.Subgraph)
    (hv : A.verts.Finite) : A.edgeSet.Finite ∧ A.edgeSet.ncard ≤ A.verts.ncard ^ 2 := by
  have hsub : A.edgeSet ⊆ Sym2.mk.uncurry '' (A.verts ×ˢ A.verts) := by
    rintro ⟨v, w⟩ he
    exact ⟨(v, w), ⟨A.edge_vert he, A.edge_vert (A.adj_symm he)⟩, rfl⟩
  have hp := hv.prod hv
  have hi := hp.image Sym2.mk.uncurry
  refine ⟨hi.subset hsub, (Set.ncard_le_ncard hsub hi).trans ?_⟩
  calc
    _ ≤ (A.verts ×ˢ A.verts).ncard := Set.ncard_image_le hp
    _ = A.verts.ncard ^ 2 := by rw [Set.ncard_prod, pow_two]

private lemma subgraph_distances_bddAbove (G : _root_.SimpleGraph V) (n : ℕ) :
    BddAbove (G.subgraphEdgeDistsToBipartite n) := by
  refine ⟨n ^ 2, ?_⟩
  rintro _ ⟨A, hcard, hfin, rfl⟩
  calc
    SimpleGraph.minEdgeDistToBipartite A ≤ A.edgeSet.ncard := Nat.sInf_le (all_edges_candidate A)
    _ ≤ A.verts.ncard ^ 2 := (finite_edges_and_bound A hfin).2
    _ = n ^ 2 := by rw [hcard]

/-- The bound on the worst bipartite edge distance yields a finite repair on each vertex set. -/
theorem local_color_of_bound {V : Type*} (G : _root_.SimpleGraph V) (f : ℕ → ℕ)
    (hh : ∀ n, G.maxSubgraphEdgeDistToBipartite n ≤ f n) (s : Finset V) :
    ∃ F : Finset (Sym2 V), F.card ≤ f s.card ∧
      ((G.deleteEdges (F : Set (Sym2 V))).induce (s : Set V)).Colorable 2 := by
  let A := (⊤ : G.Subgraph).induce (s : Set V)
  have hA : SimpleGraph.minEdgeDistToBipartite A ∈ G.subgraphEdgeDistsToBipartite s.card :=
    ⟨A, Set.ncard_coe_finset s, s.finite_toSet, rfl⟩
  have hle : SimpleGraph.minEdgeDistToBipartite A ≤ f s.card :=
    (le_csSup (subgraph_distances_bddAbove G s.card) hA).trans (hh s.card)
  have hmin : SimpleGraph.minEdgeDistToBipartite A ∈ SimpleGraph.edgeDistancesToBipartite A :=
    Nat.sInf_mem ⟨_, all_edges_candidate A⟩
  obtain ⟨E, hsub, hcolor, hcard⟩ := hmin
  have hfin : E.Finite := (finite_edges_and_bound A s.finite_toSet).1.subset hsub
  refine ⟨hfin.toFinset, ?_, ?_⟩
  · rw [← Set.ncard_eq_toFinset_card E hfin, hcard]
    exact hle
  · have hgraph : (G.deleteEdges E).induce (s : Set V) = (A.deleteEdges E).coe := by
      ext x y
      rw [induce_adj, deleteEdges_adj]
      exact ⟨fun h => ⟨⟨x.property, y.property, h.1⟩, h.2⟩, fun h => ⟨h.1.2.2, h.2⟩⟩
    rw [hfin.coe_toFinset, hgraph]
    exact hcolor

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
  obtain ⟨f, hf, hfour⟩ := Erdos74.exists_four_color_bound
  obtain ⟨V, G, hchrom, hlocal⟩ := h f hf
  have hle := (hfour G (Erdos74.local_color_of_bound G f hlocal)).chromaticNumber_le
  simp [hchrom] at hle
