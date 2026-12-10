import FormalConjecturesUtil
import Submission.HereditaryBridge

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
  obtain ⟨V, G, hchi, hbudget⟩ := h E74.counterbudget E74.counterbudget_tendsto
  have finite_edges (A : G.Subgraph) (hA : A.verts.Finite) : A.edgeSet.Finite := by
    let := hA.fintype
    rw [← A.image_coe_edgeSet_coe]
    exact (Set.toFinite A.coe.edgeSet).image _
  have delete_all (A : G.Subgraph) :
      (A.deleteEdges A.edgeSet).coe.IsBipartite := by
    refine ⟨SimpleGraph.Coloring.mk (fun _ ↦ (0 : Fin 2)) ?_⟩
    intro v w hadj
    exact (hadj.2 hadj.1).elim
  have distances_nonempty (A : G.Subgraph) :
      (Erdos74.SimpleGraph.edgeDistancesToBipartite A).Nonempty :=
    ⟨A.edgeSet.ncard, A.edgeSet, Set.Subset.rfl, delete_all A, rfl⟩
  have distance_le_edges (A : G.Subgraph) :
      Erdos74.SimpleGraph.minEdgeDistToBipartite A ≤ A.edgeSet.ncard :=
    Nat.sInf_le ⟨A.edgeSet, Set.Subset.rfl, delete_all A, rfl⟩
  have bounded (n : ℕ) :
      BddAbove (Erdos74.SimpleGraph.subgraphEdgeDistsToBipartite G n) := by
    refine ⟨n.choose 2, ?_⟩
    rintro _ ⟨A, hcard, hfin, rfl⟩
    let := hfin.fintype
    calc
      Erdos74.SimpleGraph.minEdgeDistToBipartite A ≤ A.edgeSet.ncard :=
        distance_le_edges A
      _ = (Sym2.map Subtype.val '' A.coe.edgeSet).ncard := by
        rw [A.image_coe_edgeSet_coe]
      _ ≤ A.coe.edgeSet.ncard := Set.ncard_image_le
      _ = A.coe.edgeFinset.card := by rw [Set.ncard_eq_toFinset_card']; rfl
      _ ≤ (Fintype.card A.verts).choose 2 := A.coe.card_edgeFinset_le_card_choose_two
      _ = n.choose 2 := by rw [Set.fintypeCard_eq_ncard, hcard]
  have hcolor : G.Colorable 3 := by
    apply E74.colorable_of_deletion_bounds G
    intro A hA
    obtain ⟨E, hE, hB, hcard⟩ := Nat.sInf_mem (distances_nonempty A)
    refine ⟨E, hE, (finite_edges A hA).subset hE, hB, ?_⟩
    change E.ncard = Erdos74.SimpleGraph.minEdgeDistToBipartite A at hcard
    rw [hcard]
    calc
      Erdos74.SimpleGraph.minEdgeDistToBipartite A ≤
          Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite G A.verts.ncard :=
        le_csSup (bounded A.verts.ncard) ⟨A, rfl, hA, rfl⟩
      _ ≤ E74.counterbudget A.verts.ncard := hbudget A.verts.ncard
  exact (SimpleGraph.chromaticNumber_ne_top_iff_exists.mpr ⟨3, hcolor⟩) hchi
