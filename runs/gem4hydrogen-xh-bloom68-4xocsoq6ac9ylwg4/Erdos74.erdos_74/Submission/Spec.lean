import FormalConjecturesUtil
import Submission.QuotientDescent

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
  classical
  intro h
  obtain ⟨V, G, hchi, hmax⟩ := h Erdos74Disproof.f Erdos74Disproof.tendsto_f
  have hnc : ¬ G.Colorable 3 := by
    intro hcol
    have hle : G.chromaticNumber ≤ (3 : ℕ∞) := hcol.chromaticNumber_le
    rw [hchi] at hle
    norm_num at hle
  have hbip_all : ∀ {B : G.Subgraph}, (B.deleteEdges B.edgeSet).coe.IsBipartite := by
    intro B
    refine ⟨Coloring.mk (fun _ => (0 : Fin 2)) ?_⟩
    intro u v huv _
    rw [Subgraph.coe_adj, Subgraph.deleteEdges_adj] at huv
    exact huv.2 huv.1
  have h_edgeSet_ncard : ∀ {B : G.Subgraph}, B.verts.Finite → B.edgeSet.ncard ≤ B.verts.ncard * B.verts.ncard := by
    intro B hBfin
    let S := hBfin.toFinset
    have hS_eq : (S : Set V) = B.verts := hBfin.coe_toFinset
    have hBcard : S.card = B.verts.ncard := by rw [← Set.ncard_coe_finset, hS_eq]
    let fPair : V × V → Sym2 V := fun p => s(p.1, p.2)
    have hsub : B.edgeSet ⊆ ((S ×ˢ S).image fPair : Set (Sym2 V)) := by
      intro e he
      induction e using Sym2.ind with | _ u v =>
      have hadj : B.Adj u v := he
      have hu : u ∈ S := hBfin.mem_toFinset.mpr (B.edge_vert hadj)
      have hv : v ∈ S := hBfin.mem_toFinset.mpr (B.edge_vert hadj.symm)
      rw [Finset.mem_coe, Finset.mem_image]
      exact ⟨(u, v), Finset.mem_product.mpr ⟨hu, hv⟩, rfl⟩
    have hle1 : B.edgeSet.ncard ≤ (((S ×ˢ S).image fPair : Finset (Sym2 V)) : Set (Sym2 V)).ncard :=
      Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    rw [Set.ncard_coe_finset] at hle1
    have hle2 : ((S ×ˢ S).image fPair).card ≤ (S ×ˢ S).card := Finset.card_image_le
    rw [Finset.card_product, hBcard] at hle2
    omega
  have hbound : ∀ A : G.Subgraph, A.verts.Finite →
      ∃ E : Set (Sym2 V), E ⊆ A.edgeSet ∧ (A.deleteEdges E).coe.IsBipartite ∧
        E.ncard ≤ Erdos74Disproof.f A.verts.ncard := by
    intro A hAfin
    let n := A.verts.ncard
    have hbdd : BddAbove (Erdos74.SimpleGraph.subgraphEdgeDistsToBipartite G n) := by
      refine ⟨n * n, ?_⟩
      rintro k ⟨B, hBcard, hBfin, rfl⟩
      have hBmem : B.edgeSet.ncard ∈ Erdos74.SimpleGraph.edgeDistancesToBipartite B :=
        ⟨B.edgeSet, Set.Subset.rfl, hbip_all, rfl⟩
      have hle1 : Erdos74.SimpleGraph.minEdgeDistToBipartite B ≤ B.edgeSet.ncard :=
        Nat.sInf_le hBmem
      have hle2 := h_edgeSet_ncard hBfin
      rw [hBcard] at hle2
      exact hle1.trans hle2
    have hAmem : Erdos74.SimpleGraph.minEdgeDistToBipartite A ∈
        Erdos74.SimpleGraph.subgraphEdgeDistsToBipartite G n :=
      ⟨A, rfl, hAfin, rfl⟩
    have hle_max : Erdos74.SimpleGraph.minEdgeDistToBipartite A ≤
        Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite G n :=
      le_csSup hbdd hAmem
    have hle_f : Erdos74.SimpleGraph.minEdgeDistToBipartite A ≤ Erdos74Disproof.f n :=
      hle_max.trans (hmax n)
    have hne : (Erdos74.SimpleGraph.edgeDistancesToBipartite A).Nonempty :=
      ⟨A.edgeSet.ncard, A.edgeSet, Set.Subset.rfl, hbip_all, rfl⟩
    obtain ⟨E, hEA, hEbip, hEcard⟩ := Nat.sInf_mem hne
    exact ⟨E, hEA, hEbip, hEcard ▸ hle_f⟩
  exact Erdos74Disproof.no_bad_graph G hnc hbound
