import FormalConjecturesUtil
import Submission.Witness
import Submission.SubgraphCuts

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

open Erdos74Finite

lemma minEdgeDist_attained {G : SimpleGraph V} (A : G.Subgraph) :
    SimpleGraph.minEdgeDistToBipartite A ∈ SimpleGraph.edgeDistancesToBipartite A := by
  apply Nat.sInf_mem
  exact ⟨A.edgeSet.ncard, A.edgeSet, Set.Subset.rfl, subgraph_delete_all_bipartite A, rfl⟩

lemma minEdgeDist_le_square {G : SimpleGraph V} (A : G.Subgraph) (h : A.verts.Finite) :
    SimpleGraph.minEdgeDistToBipartite A ≤ A.verts.ncard ^ 2 := by
  apply le_trans (Nat.sInf_le (show A.edgeSet.ncard ∈
    SimpleGraph.edgeDistancesToBipartite A from
    ⟨A.edgeSet, Set.Subset.rfl, subgraph_delete_all_bipartite A, rfl⟩))
  exact subgraph_edges_le_square A h

lemma subgraphEdgeDists_bddAbove (G : SimpleGraph V) (n : ℕ) :
    BddAbove (SimpleGraph.subgraphEdgeDistsToBipartite G n) := by
  refine ⟨n ^ 2, ?_⟩
  rintro k ⟨A, hcard, hfinite, rfl⟩
  simpa [hcard] using minEdgeDist_le_square A hfinite

lemma local_cuts_of_max_bound (G : SimpleGraph V) (f : ℕ → ℕ)
    (h : ∀ n, SimpleGraph.maxSubgraphEdgeDistToBipartite G n ≤ f n) (T : Finset V) :
    Cuts (G.induce (↑T : Set V)) (f T.card) := by
  let A : G.Subgraph := (⊤ : G.Subgraph).induce (↑T : Set V)
  have hfinite : A.verts.Finite := T.finite_toSet
  have hcard : A.verts.ncard = T.card := by simp [A]
  have hmem : SimpleGraph.minEdgeDistToBipartite A ∈
      SimpleGraph.subgraphEdgeDistsToBipartite G T.card :=
    ⟨A, hcard, hfinite, rfl⟩
  have hmin : SimpleGraph.minEdgeDistToBipartite A ≤ f T.card :=
    (le_csSup (subgraphEdgeDists_bddAbove G T.card) hmem).trans (h T.card)
  obtain ⟨E, hE, hbip, heq⟩ := minEdgeDist_attained A
  let : Finite A.verts := hfinite.to_subtype
  have hc : Cuts A.coe (f T.card) :=
    cuts_mono (subgraph_cuts_of_delete A E hE hbip) (heq.trans_le hmin)
  rw [SimpleGraph.induce_eq_coe_induce_top]
  exact hc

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
  obtain ⟨V, G, htop, hG⟩ :=
    h Erdos74Finite.counterFunction Erdos74Finite.counterFunction_tendsto
  have hc : G.Colorable 3 := Erdos74Finite.local_bound_colorable G
    (Erdos74.local_cuts_of_max_bound G Erdos74Finite.counterFunction hG)
  exact (SimpleGraph.chromaticNumber_ne_top_iff_exists.mpr ⟨3, hc⟩) htop
