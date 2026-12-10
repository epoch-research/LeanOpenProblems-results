import FormalConjecturesUtil
import Submission.Hereditary
import Submission.CounterBound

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

/-
The counterexample bound is `Erdos74Proof.counterBound`.  The auxiliary
coloring theorem shows that its hereditary edge-deletion condition forces
three-colorability, even on an infinite vertex type.
-/

namespace Erdos74Proof

open SimpleGraph Erdos74

universe u
variable {V : Type u} {G : SimpleGraph V}

private theorem delete_all_bipartite (A : G.Subgraph) :
    (A.deleteEdges A.edgeSet).coe.IsBipartite := by
  refine ⟨Coloring.mk (fun _ ↦ (0 : Fin 2)) ?_⟩
  intro x y hxy
  exact (hxy.2 hxy.1).elim

private theorem distances_nonempty (A : G.Subgraph) :
    (Erdos74.SimpleGraph.edgeDistancesToBipartite A).Nonempty := by
  exact ⟨A.edgeSet.ncard, A.edgeSet, Set.Subset.rfl, delete_all_bipartite A, rfl⟩

private theorem min_le_edges (A : G.Subgraph) :
    Erdos74.SimpleGraph.minEdgeDistToBipartite A ≤ A.edgeSet.ncard :=
  Nat.sInf_le ⟨A.edgeSet, Set.Subset.rfl, delete_all_bipartite A, rfl⟩

private theorem edge_count_bound (A : G.Subgraph) (hA : A.verts.Finite) :
    A.edgeSet.ncard ≤ A.verts.ncard.choose 2 := by
  classical
  let : Fintype A.verts := hA.fintype
  calc
    A.edgeSet.ncard = A.coe.edgeSet.ncard := by
      rw [← A.image_coe_edgeSet_coe,
        Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)]
    _ = A.coe.edgeFinset.card := by
      rw [SimpleGraph.edgeFinset, Set.ncard_eq_toFinset_card']
    _ ≤ (Fintype.card A.verts).choose 2 := SimpleGraph.card_edgeFinset_le_card_choose_two
    _ = A.verts.ncard.choose 2 := by rw [Set.fintypeCard_eq_ncard]

private theorem subgraph_distances_bounded (G : SimpleGraph V) (n : ℕ) :
    BddAbove (Erdos74.SimpleGraph.subgraphEdgeDistsToBipartite G n) := by
  refine ⟨n.choose 2, ?_⟩
  rintro d ⟨A, hcard, hAfin, rfl⟩
  exact (min_le_edges A).trans (by simpa only [hcard] using edge_count_bound A hAfin)

private theorem min_le_max (A : G.Subgraph) (hA : A.verts.Finite) :
    Erdos74.SimpleGraph.minEdgeDistToBipartite A ≤
      Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite G A.verts.ncard :=
  le_csSup (subgraph_distances_bounded G A.verts.ncard) ⟨A, rfl, hA, rfl⟩

/-- Interpret the original infimum and supremum as actual finite edge deletions. -/
theorem small_of_profile (G : SimpleGraph V)
    (h : ∀ n, Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite G n ≤ counterBound n) :
    SmallBipartizations G := by
  intro k hk A hA hcard
  have hm : Erdos74.SimpleGraph.minEdgeDistToBipartite A ∈
      Erdos74.SimpleGraph.edgeDistancesToBipartite A :=
    Nat.sInf_mem (distances_nonempty A)
  obtain ⟨E, hEA, hEB, heq⟩ := hm
  refine ⟨E, hEA, ?_, hEB⟩
  have hle : E.ncard ≤ counterBound A.verts.ncard :=
    heq.le.trans ((min_le_max A hA).trans (h _))
  exact hle.trans_lt (counterBound_lt _ _ hk hcard)

end Erdos74Proof

theorem Erdos74.erdos_74.disproof : ¬ (type_of% @Erdos74.erdos_74) := by
  intro h
  obtain ⟨V, G, hchi, hbound⟩ :=
    h Erdos74Proof.counterBound Erdos74Proof.counterBound_tendsto
  have hc := Erdos74Proof.colorable_of_small_bipartizations G
    (Erdos74Proof.small_of_profile G hbound)
  exact (SimpleGraph.chromaticNumber_ne_top_iff_exists.mpr ⟨3, hc⟩) hchi
