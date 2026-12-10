import FormalConjecturesUtil
import Submission.LayerColor
import Submission.HitterBudget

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


private theorem subgraph_edgeSet_bound {G : _root_.SimpleGraph V} (A : G.Subgraph)
    (h : A.verts.Finite) : A.edgeSet.Finite ∧ A.edgeSet.ncard ≤ (A.verts.ncard+1).choose 2 := by
  classical
  have hincl : A.edgeSet ⊆ (h.toFinset.sym2 : Set (Sym2 V)) := by
    intro e he
    exact Finset.mem_sym2_iff.mpr (fun x hx => h.mem_toFinset.mpr (Subgraph.mem_verts_of_mem_edge he hx))
  refine ⟨h.toFinset.sym2.finite_toSet.subset hincl,?_⟩
  calc
    A.edgeSet.ncard ≤ (h.toFinset.sym2 : Set (Sym2 V)).ncard := Set.ncard_le_ncard hincl h.toFinset.sym2.finite_toSet
    _ = h.toFinset.sym2.card := Set.ncard_coe_finset _
    _ = _ := by rw [Finset.card_sym2,← Set.ncard_eq_toFinset_card _ h]

private theorem all_edges_deletion_mem {G : _root_.SimpleGraph V} (A : G.Subgraph) :
    A.edgeSet.ncard ∈ SimpleGraph.edgeDistancesToBipartite A := by
  refine ⟨A.edgeSet,Set.Subset.rfl,?_,rfl⟩
  refine ⟨_root_.SimpleGraph.Coloring.mk (fun _ => 0) ?_⟩
  intro v w hvw
  exact (hvw.2 hvw.1).elim

private theorem bdd_subgraph_distances {G : _root_.SimpleGraph V} (n : ℕ) :
    BddAbove (G.subgraphEdgeDistsToBipartite n) := by
  refine ⟨(n+1).choose 2,?_⟩
  rintro k ⟨A,hcard,hfin,rfl⟩
  calc
    SimpleGraph.minEdgeDistToBipartite A ≤ A.edgeSet.ncard := Nat.sInf_le (all_edges_deletion_mem A)
    _ ≤ (n+1).choose 2 := hcard ▸ (subgraph_edgeSet_bound A hfin).2

private theorem local_bipartite_deletion {G : _root_.SimpleGraph V} {f : ℕ → ℕ}
    (h : ∀ n, G.maxSubgraphEdgeDistToBipartite n ≤ f n) (S : Finset V) :
    ∃ D : Finset (Sym2 V), D.card ≤ f S.card ∧
      ((G.deleteEdges (D : Set (Sym2 V))).induce (S : Set V)).IsBipartite := by
  classical
  let A : G.Subgraph := (⊤ : G.Subgraph).induce (S : Set V)
  have hfin : A.verts.Finite := S.finite_toSet
  have hcard : A.verts.ncard = S.card := Set.ncard_coe_finset S
  have hmin : SimpleGraph.minEdgeDistToBipartite A ≤ G.maxSubgraphEdgeDistToBipartite S.card :=
    le_csSup (bdd_subgraph_distances S.card) ⟨A,hcard,hfin,rfl⟩
  have hm : SimpleGraph.minEdgeDistToBipartite A ∈ SimpleGraph.edgeDistancesToBipartite A :=
    Nat.sInf_mem ⟨_,all_edges_deletion_mem A⟩
  obtain ⟨E,hEA,hEB,hEq⟩ := hm
  have hEF := (subgraph_edgeSet_bound A hfin).1.subset hEA
  refine ⟨hEF.toFinset,?_,?_⟩
  · rw [←Set.ncard_eq_toFinset_card _ hEF,hEq]
    exact hmin.trans (h _)
  · rw [hEF.coe_toFinset]
    have eqG : (G.deleteEdges E).induce (S : Set V) = (A.deleteEdges E).coe := by
      ext x y
      change (G.deleteEdges E).Adj x.1 y.1 ↔
          (x.1 ∈ (S : Set V) ∧ y.1 ∈ (S : Set V) ∧ G.Adj x.1 y.1) ∧ s(x.1,y.1) ∉ E
      rw [_root_.SimpleGraph.deleteEdges_adj]
      simp only [x.2,y.2,true_and]
    exact eqG ▸ hEB

end Erdos74

theorem Erdos74.erdos_74.disproof : ¬ (type_of% @Erdos74.erdos_74) := by
  intro h
  let L (r : ℕ) := 100*(r+1)^2
  let B (r : ℕ) := (L r + 1)^(r/4 + 2)
  obtain ⟨f,hf,hs⟩ := Erdos74.slow_budget B 4 (by decide)
  obtain ⟨V,G,hχ,hfG⟩ := h f hf
  have hc := Erdos74.colorable_from_hitters G fun r =>
    Erdos74.boundedHitter G (L r) (r/4) (hs r) (Erdos74.local_bipartite_deletion hfG)
  exact (chromaticNumber_ne_top_iff_exists.mpr ⟨12,hc⟩) hχ
