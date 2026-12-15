import FormalConjecturesUtil
import Submission.Main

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

end Erdos74

theorem Erdos74.erdos_74.disproof : ¬ (type_of% @Erdos74.erdos_74) := by
  intro h
  obtain ⟨V, G, hTop, hBound⟩ := h Erdos74Proof.erdos74CounterFn Erdos74Proof.tendsto_erdos74CounterFn
  have hCol4 : G.Colorable 4 := by
    refine Erdos74Proof.colorable_four_of_local_bipartization G ?_
    intro A hFinA
    have hEdgeFinAndBound : ∀ (B : G.Subgraph), B.verts.Finite →
        B.edgeSet.Finite ∧ B.edgeSet.ncard ≤ B.verts.ncard * B.verts.ncard := by
      intro B hFinB
      let img : Set (Sym2 V) := (fun p : V × V => s(p.1, p.2)) '' (B.verts ×ˢ B.verts)
      have hSub : B.edgeSet ⊆ img := by
        intro e he
        induction e using Sym2.ind with
        | _ x y =>
          have hadj : B.Adj x y := he
          exact ⟨(x, y), ⟨B.edge_vert hadj, B.edge_vert hadj.symm⟩, rfl⟩
      have hProdFin : (B.verts ×ˢ B.verts).Finite := hFinB.prod hFinB
      have hImgFin : img.Finite := hProdFin.image _
      refine ⟨hImgFin.subset hSub, ?_⟩
      calc B.edgeSet.ncard
          ≤ img.ncard := Set.ncard_le_ncard hSub hImgFin
        _ ≤ (B.verts ×ˢ B.verts).ncard := Set.ncard_image_le hProdFin
        _ = B.verts.ncard * B.verts.ncard := Set.ncard_prod
    have hSelfBip : ∀ (B : G.Subgraph),
        B.edgeSet.ncard ∈ Erdos74.SimpleGraph.edgeDistancesToBipartite B := by
      intro B
      refine ⟨B.edgeSet, Set.Subset.rfl, ?_, rfl⟩
      refine ⟨SimpleGraph.Coloring.mk (fun _ => (0 : Fin 2)) ?_⟩
      intro x y hxy
      exfalso
      have hdel := (SimpleGraph.Subgraph.deleteEdges_adj B.edgeSet x.1 y.1).mp hxy
      exact hdel.2 hdel.1
    have hNonemptyA : (Erdos74.SimpleGraph.edgeDistancesToBipartite A).Nonempty :=
      ⟨A.edgeSet.ncard, hSelfBip A⟩
    have hMemMin : Erdos74.SimpleGraph.minEdgeDistToBipartite A ∈
        Erdos74.SimpleGraph.edgeDistancesToBipartite A :=
      Nat.sInf_mem hNonemptyA
    obtain ⟨E, hEsub, hEbip, hEcard⟩ := hMemMin
    have hBdd : BddAbove (Erdos74.SimpleGraph.subgraphEdgeDistsToBipartite G A.verts.ncard) := by
      refine ⟨A.verts.ncard * A.verts.ncard, ?_⟩
      rintro _ ⟨B, hBcard, hBfin, rfl⟩
      have hLeSelf : Erdos74.SimpleGraph.minEdgeDistToBipartite B ≤ B.edgeSet.ncard :=
        Nat.sInf_le (hSelfBip B)
      calc Erdos74.SimpleGraph.minEdgeDistToBipartite B
          ≤ B.edgeSet.ncard := hLeSelf
        _ ≤ B.verts.ncard * B.verts.ncard := (hEdgeFinAndBound B hBfin).2
        _ = A.verts.ncard * A.verts.ncard := by rw [hBcard]
    have hMinLeMax : Erdos74.SimpleGraph.minEdgeDistToBipartite A ≤
        Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite G A.verts.ncard :=
      le_csSup hBdd ⟨A, rfl, hFinA, rfl⟩
    refine ⟨E, hEsub, (hEdgeFinAndBound A hFinA).1.subset hEsub, ?_, hEbip⟩
    rw [hEcard]
    exact hMinLeMax.trans (hBound A.verts.ncard)
  exact Erdos74Proof.not_chromaticNumber_eq_top_of_colorable hCol4 hTop
