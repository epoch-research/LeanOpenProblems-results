import FormalConjecturesUtil
import Submission.Scales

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

private lemma edgeSet_ncard_mem_edgeDistances {G : SimpleGraph V} (A : G.Subgraph) :
    A.edgeSet.ncard ∈ SimpleGraph.edgeDistancesToBipartite A := by
  refine ⟨A.edgeSet, Set.Subset.rfl, ⟨Coloring.mk (fun _ ↦ 0) ?_⟩, rfl⟩
  intro x y hxy
  exact (hxy.2 hxy.1).elim

private lemma edgeSet_subset_pairs {G : SimpleGraph V} (A : G.Subgraph) (hA : A.verts.Finite) :
    A.edgeSet ⊆ (hA.toFinset.sym2 : Set (Sym2 V)) :=
  fun _ he ↦ Finset.mem_sym2_iff.mpr fun _ hv ↦
    hA.mem_toFinset.mpr (Subgraph.mem_verts_of_mem_edge he hv)

private lemma bddAbove_subgraphEdgeDists (G : SimpleGraph V) (n : ℕ) :
    BddAbove (G.subgraphEdgeDistsToBipartite n) := by
  refine ⟨(n + 1).choose 2, ?_⟩
  rintro _ ⟨A, hcard, hA, rfl⟩
  calc
    SimpleGraph.minEdgeDistToBipartite A ≤ A.edgeSet.ncard :=
      Nat.sInf_le (edgeSet_ncard_mem_edgeDistances A)
    _ ≤ (hA.toFinset.sym2 : Set (Sym2 V)).ncard :=
      Set.ncard_le_ncard (edgeSet_subset_pairs A hA) hA.toFinset.sym2.finite_toSet
    _ = (n + 1).choose 2 := by
      rw [Set.ncard_coe_finset, Finset.card_sym2, ← Set.ncard_eq_toFinset_card _ hA, hcard]

/-- A bound on the extremal distance supplies a finite edge deletion budget on `U`. -/
theorem localBudget_of_max_le (G : SimpleGraph V) (U : Finset V) (k : ℕ)
    (h : G.maxSubgraphEdgeDistToBipartite U.card ≤ k) : E74.localBudget G U k := by
  let A : G.Subgraph := (⊤ : G.Subgraph).induce (U : Set V)
  have hA : A.verts.Finite := U.finite_toSet
  have hmem : SimpleGraph.minEdgeDistToBipartite A ∈ G.subgraphEdgeDistsToBipartite U.card :=
    ⟨A, Set.ncard_coe_finset U, hA, rfl⟩
  have hmin : SimpleGraph.minEdgeDistToBipartite A ≤ k :=
    (le_csSup (bddAbove_subgraphEdgeDists G U.card) hmem).trans h
  have hatt : SimpleGraph.minEdgeDistToBipartite A ∈ SimpleGraph.edgeDistancesToBipartite A :=
    Nat.sInf_mem ⟨_, edgeSet_ncard_mem_edgeDistances A⟩
  obtain ⟨E, hE, hcolor, hcard⟩ := hatt
  have hfin : E.Finite :=
    hA.toFinset.sym2.finite_toSet.subset (hE.trans (edgeSet_subset_pairs A hA))
  refine ⟨hfin.toFinset, ?_, ?_⟩
  · rwa [← Set.ncard_eq_toFinset_card _ hfin, hcard]
  · have hgraph : (G.deleteEdges E).induce (U : Set V) = (A.deleteEdges E).coe := by
      ext x y
      change (G.deleteEdges E).Adj x.val y.val ↔ (A.deleteEdges E).Adj x.val y.val
      simp [A]
    rwa [hfin.coe_toFinset, hgraph]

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
  obtain ⟨f, hf, hslow⟩ := E74.slow_budget E74.testSize
  intro h
  obtain ⟨V, G, htop, hG⟩ := h f hf
  have hc : G.Colorable 4 := by
    apply E74.four_color_of_tests
    intro i U hU
    exact Erdos74.localBudget_of_max_le G U i ((hG U.card).trans (hslow i U.card hU))
  exact (SimpleGraph.chromaticNumber_ne_top_iff_exists.mpr ⟨4, hc⟩) htop
