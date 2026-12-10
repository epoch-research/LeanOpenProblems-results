import FormalConjecturesUtil
import Submission.Budget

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

namespace Erdos74

universe u

private theorem delete_all_bipartite {V : Type u} {G : SimpleGraph V}
    (A : G.Subgraph) : IsBipartite (A.deleteEdges A.edgeSet).coe := by
  have heq : (A.deleteEdges A.edgeSet).coe = ⊥ := by
    ext v w
    change (A.Adj v.val w.val ∧ ¬ A.Adj v.val w.val) ↔ False
    simp
  rw [heq]
  exact Colorable.mono (by decide : 1 ≤ 2) (colorable_one_iff.mpr rfl)

private theorem edge_distances_nonempty {V : Type u} {G : SimpleGraph V}
    (A : G.Subgraph) : (SimpleGraph.edgeDistancesToBipartite A).Nonempty := by
  exact ⟨A.edgeSet.ncard, A.edgeSet, Set.Subset.rfl, delete_all_bipartite A, rfl⟩

private theorem finite_edge_set {V : Type u} {G : SimpleGraph V}
    (A : G.Subgraph) (hA : A.verts.Finite) : A.edgeSet.Finite := by
  let := hA.fintype
  rw [← A.image_coe_edgeSet_coe]
  exact (Set.toFinite _).image _

private theorem min_distance_bound {V : Type u} {G : SimpleGraph V}
    (A : G.Subgraph) (hA : A.verts.Finite) :
    SimpleGraph.minEdgeDistToBipartite A ≤ A.verts.ncard.choose 2 := by
  classical
  have hm : SimpleGraph.minEdgeDistToBipartite A ≤ A.edgeSet.ncard :=
    Nat.sInf_le ⟨A.edgeSet, Set.Subset.rfl, delete_all_bipartite A, rfl⟩
  apply hm.trans
  have hcard : A.edgeSet.ncard = A.coe.edgeSet.ncard := by
    rw [← A.image_coe_edgeSet_coe]
    exact Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)
  let := hA.fintype
  rw [hcard, ← Set.fintypeCard_eq_ncard, card_edgeSet]
  simpa only [Set.fintypeCard_eq_ncard] using A.coe.card_edgeFinset_le_card_choose_two

private theorem distances_bounded {V : Type u} (G : SimpleGraph V) (n : ℕ) :
    BddAbove (SimpleGraph.subgraphEdgeDistsToBipartite G n) := by
  refine ⟨n.choose 2, ?_⟩
  rintro k ⟨A, hcard, hfin, rfl⟩
  simpa [hcard] using min_distance_bound A hfin

/-- The stated supremum bound supplies an actual finite deletion set on each
finite induced subgraph. The infimum is attained and the supremum is bounded. -/
private theorem local_deletion_of_profile {V : Type u} (G : SimpleGraph V)
    (f : ℕ → ℕ) (h : ∀ n, SimpleGraph.maxSubgraphEdgeDistToBipartite G n ≤ f n)
    (U : Finset V) :
    ∃ E : Finset (Sym2 V), E.card ≤ f U.card ∧
      ((G.deleteEdges (E : Set (Sym2 V))).induce (U : Set V)).IsBipartite := by
  classical
  let A : G.Subgraph := (⊤ : G.Subgraph).induce (U : Set V)
  have hA : A.verts.Finite := U.finite_toSet
  have hcard : A.verts.ncard = U.card := by simp [A]
  have hmin : SimpleGraph.minEdgeDistToBipartite A ≤ f U.card := by
    exact (le_csSup (distances_bounded G U.card) ⟨A, hcard, hA, rfl⟩).trans (h _)
  obtain ⟨E, hE, hb, heq⟩ := Nat.sInf_mem (edge_distances_nonempty A)
  have hEfin : E.Finite := (finite_edge_set A hA).subset hE
  have hEcard : E.ncard ≤ f U.card := heq ▸ hmin
  refine ⟨hEfin.toFinset, ?_, ?_⟩
  · simpa only [Set.ncard_eq_toFinset_card E hEfin] using hEcard
  · obtain ⟨C⟩ := hb
    refine ⟨Coloring.mk (fun v => C ⟨v.val, v.property⟩) ?_⟩
    intro v w hvw
    apply C.valid
    change (v.val ∈ (U : Set V) ∧ w.val ∈ (U : Set V) ∧ G.Adj v.val w.val) ∧
      s(v.val, w.val) ∉ E
    obtain ⟨hadj, hnot⟩ := deleteEdges_adj.mp hvw
    exact ⟨⟨v.property, w.property, hadj⟩, by simpa using hnot⟩

end Erdos74

theorem Erdos74.erdos_74.disproof : ¬ (type_of% @Erdos74.erdos_74) := by
  intro h
  obtain ⟨V, G, hinfinite, hprofile⟩ :=
    h SlowBipartization.budget SlowBipartization.budget_tendsto
  have hc : G.Colorable 4 := SlowBipartization.colorable_of_local_deletions G
    (Erdos74.local_deletion_of_profile G SlowBipartization.budget hprofile)
  exact (G.chromaticNumber_ne_top_iff_exists.mpr ⟨4, hc⟩) hinfinite

