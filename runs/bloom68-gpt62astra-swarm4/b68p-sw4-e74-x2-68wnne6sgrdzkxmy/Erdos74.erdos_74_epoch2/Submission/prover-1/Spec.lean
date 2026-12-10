import FormalConjecturesUtil
import Submission.Branch
import Submission.Glue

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

/-- Deleting the full edge set is always an admissible bipartization. -/
private lemma allEdges_admissible {G : SimpleGraph V} (A : G.Subgraph) :
    A.edgeSet.ncard ∈ SimpleGraph.edgeDistancesToBipartite A := by
  refine ⟨A.edgeSet, Set.Subset.rfl, ?_, rfl⟩
  refine ⟨Coloring.mk (fun _ ↦ (0 : Fin 2)) ?_⟩
  intro x y hxy
  exact (hxy.2 (Subgraph.mem_edgeSet.mpr hxy.1)).elim

/-- A uniform finite bound for the edge sets of every admissible `n`-vertex subgraph. -/
private lemma finite_edges_bound {G : SimpleGraph V} (A : G.Subgraph) (h : A.verts.Finite) :
    A.edgeSet.Finite ∧ A.edgeSet.ncard ≤ (A.verts.ncard + 1).choose 2 := by
  classical
  have hs : A.edgeSet ⊆ (h.toFinset.sym2 : Set (Sym2 V)) := by
    intro e he
    exact Finset.mem_sym2_iff.mpr fun a ha ↦ h.mem_toFinset.mpr (A.mem_verts_of_mem_edge he ha)
  refine ⟨h.toFinset.sym2.finite_toSet.subset hs, ?_⟩
  simpa only [Set.ncard_coe_finset, Finset.card_sym2, Set.ncard_eq_toFinset_card _ h] using
    (Set.ncard_le_ncard hs h.toFinset.sym2.finite_toSet)

private lemma localDel_of_bound {G : SimpleGraph V} {f : ℕ → ℕ}
    (hf : ∀ n, G.maxSubgraphEdgeDistToBipartite n ≤ f n) : E74.LocalDel f G := by
  classical
  intro W
  let A := (⊤ : G.Subgraph).induce (W : Set V)
  have hv : A.verts = (W : Set V) := rfl
  have hfin : A.verts.Finite := hv ▸ W.finite_toSet
  have hcard : A.verts.ncard = W.card := by simp [hv]
  have hsup : BddAbove (G.subgraphEdgeDistsToBipartite W.card) := by
    refine ⟨(W.card + 1).choose 2, ?_⟩
    rintro _ ⟨B, hn, hb, rfl⟩
    exact (Nat.sInf_le (allEdges_admissible B)).trans (hn ▸ (finite_edges_bound B hb).2)
  have ha : SimpleGraph.minEdgeDistToBipartite A ∈ G.subgraphEdgeDistsToBipartite W.card :=
    ⟨A, hcard, hfin, rfl⟩
  have hbound : SimpleGraph.minEdgeDistToBipartite A ≤ f W.card :=
    (le_csSup hsup ha).trans (hf _)
  have hmem := Nat.sInf_mem (Set.nonempty_of_mem (allEdges_admissible A))
  rcases hmem with ⟨D, hsub, hbi, hsize⟩
  have hD : D.Finite := (finite_edges_bound A hfin).1.subset hsub
  refine ⟨hD.toFinset, ?_, ?_⟩
  · rw [← Set.ncard_eq_toFinset_card _ hD]
    exact hsize ▸ hbound
  · rw [hD.coe_toFinset]
    have heq : (G.deleteEdges D).induce (W : Set V) = (A.deleteEdges D).coe := by
      ext x y
      rw [SimpleGraph.induce_adj, SimpleGraph.deleteEdges_adj]
      change G.Adj x.val y.val ∧ s(x.val, y.val) ∉ D ↔
        (x.val ∈ W ∧ y.val ∈ W ∧ G.Adj x.val y.val) ∧ s(x.val, y.val) ∉ D
      simp
    rw [heq]
    exact hbi

end Erdos74

theorem Erdos74.erdos_74.disproof : ¬ (type_of% @Erdos74.erdos_74) := by
  intro h
  obtain ⟨f, hf, hblock⟩ := E74.slow_blockers (fun i => 100 * (i + 2) ^ 5)
  obtain ⟨V, G, hchi, hlocal⟩ := h f hf
  have hc := E74.colorable_of_blockers G (hblock G (Erdos74.localDel_of_bound hlocal))
  have hle := hc.chromaticNumber_le
  rw [hchi] at hle
  norm_num at hle
