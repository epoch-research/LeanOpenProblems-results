import FormalConjecturesUtil
import Submission.GraphBridge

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
  obtain ⟨V, G, hchrom, hdist⟩ :=
    h Erdos74Proof.thresholdF Erdos74Proof.tendsto_thresholdF
  -- Helper: deleting all edges of any subgraph makes it bipartite
  have hdel_all_bip : ∀ (B : G.Subgraph), IsBipartite (B.deleteEdges B.edgeSet).coe := by
    intro B
    refine ⟨SimpleGraph.Coloring.mk (fun _ ↦ (0 : Fin 2)) ?_⟩
    intro x y hadj
    rw [SimpleGraph.Subgraph.coe_adj, SimpleGraph.Subgraph.deleteEdges_adj] at hadj
    exact False.elim (hadj.2 (SimpleGraph.Subgraph.mem_edgeSet.mpr hadj.1))
  -- Helper: subgraphEdgeDistsToBipartite G m is bounded above by m * m
  have hbdd : ∀ m : ℕ, BddAbove (Erdos74.SimpleGraph.subgraphEdgeDistsToBipartite G m) := by
    intro m
    refine ⟨m * m, ?_⟩
    rintro k ⟨B, hB_ncard, hB_fin, rfl⟩
    have hmem_all : B.edgeSet.ncard ∈ Erdos74.SimpleGraph.edgeDistancesToBipartite B :=
      ⟨B.edgeSet, Set.Subset.rfl, hdel_all_bip B, rfl⟩
    have hmin_le : Erdos74.SimpleGraph.minEdgeDistToBipartite B ≤ B.edgeSet.ncard :=
      Nat.sInf_le hmem_all
    classical
    let F : Finset V := hB_fin.toFinset
    have hF_card : F.card = m := by
      have h1 : B.verts.ncard = F.card := Set.ncard_eq_toFinset_card B.verts hB_fin
      omega
    let P : Finset (Sym2 V) := (F ×ˢ F).image (fun p ↦ s(p.1, p.2))
    have hsubP : B.edgeSet ⊆ (P : Set (Sym2 V)) := by
      intro e he
      induction e using Sym2.ind with
      | _ u v =>
        have hadjB : B.Adj u v := he
        have huF : u ∈ F := (Set.Finite.mem_toFinset hB_fin).mpr (B.edge_vert hadjB)
        have hvF : v ∈ F := (Set.Finite.mem_toFinset hB_fin).mpr (B.edge_vert hadjB.symm)
        simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_product, P]
        exact ⟨(u, v), ⟨huF, hvF⟩, rfl⟩
    have hncard_le : B.edgeSet.ncard ≤ P.card := by
      rw [← Set.ncard_coe_finset P]
      exact Set.ncard_le_ncard hsubP P.finite_toSet
    have hP_card : P.card ≤ m * m := by
      calc
        P.card ≤ (F ×ˢ F).card := Finset.card_image_le
        _ = F.card * F.card := Finset.card_product F F
        _ = m * m := by rw [hF_card]
    exact hmin_le.trans (hncard_le.trans hP_card)
  -- Extract local bipartite edge-deletion witnesses for every U : Finset V
  have hlocal : ∀ (U : Finset V), ∃ (E : Set (Sym2 V)),
      E ⊆ ((⊤ : G.Subgraph).induce (U : Set V)).edgeSet ∧
      E.ncard ≤ Erdos74Proof.thresholdF U.card ∧
      IsBipartite (((⊤ : G.Subgraph).induce (U : Set V)).deleteEdges E).coe := by
    intro U
    let A : G.Subgraph := (⊤ : G.Subgraph).induce (U : Set V)
    have hA_verts : A.verts = (U : Set V) := rfl
    have hA_fin : A.verts.Finite := by
      rw [hA_verts]
      exact U.finite_toSet
    have hA_ncard : A.verts.ncard = U.card := by
      rw [hA_verts]
      exact Set.ncard_coe_finset U
    have hA_in : Erdos74.SimpleGraph.minEdgeDistToBipartite A ∈
        Erdos74.SimpleGraph.subgraphEdgeDistsToBipartite G U.card :=
      ⟨A, hA_ncard, hA_fin, rfl⟩
    have hmin_le_max : Erdos74.SimpleGraph.minEdgeDistToBipartite A ≤
        Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite G U.card :=
      le_csSup (hbdd U.card) hA_in
    have hmin_le_f : Erdos74.SimpleGraph.minEdgeDistToBipartite A ≤
        Erdos74Proof.thresholdF U.card :=
      hmin_le_max.trans (hdist U.card)
    have hne : (Erdos74.SimpleGraph.edgeDistancesToBipartite A).Nonempty :=
      ⟨A.edgeSet.ncard, A.edgeSet, Set.Subset.rfl, hdel_all_bip A, rfl⟩
    have hmin_mem : Erdos74.SimpleGraph.minEdgeDistToBipartite A ∈
        Erdos74.SimpleGraph.edgeDistancesToBipartite A :=
      Nat.sInf_mem hne
    obtain ⟨E, hE_sub, hE_bip, hE_eq⟩ := hmin_mem
    exact ⟨E, hE_sub, hE_eq ▸ hmin_le_f, hE_bip⟩
  -- Apply global 3-colorability theorem and contradict G.chromaticNumber = ⊤
  have hcol3 : G.Colorable 3 :=
    Erdos74Proof.colorable_three_of_local_bipartite_dist G hlocal
  have hle3 : G.chromaticNumber ≤ (3 : ℕ∞) := hcol3.chromaticNumber_le
  rw [hchrom] at hle3
  exact absurd hle3 (not_le_of_gt (ENat.natCast_lt_top 3))
