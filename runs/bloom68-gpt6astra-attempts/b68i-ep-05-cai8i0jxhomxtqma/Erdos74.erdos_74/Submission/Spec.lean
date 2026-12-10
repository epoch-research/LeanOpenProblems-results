import FormalConjecturesUtil
import Submission.Multiscale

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

/- The following lemmas connect the natural infimum and supremum in the
statement to actual finite sets of deleted edges. -/

namespace BipartizationBound

variable {G : SimpleGraph V}

lemma delete_all (A : (G : SimpleGraph V).Subgraph) :
    (A.deleteEdges A.edgeSet).coe = ⊥ := by
  ext u v
  change (A.Adj u.val v.val ∧ ¬ A.Adj u.val v.val) ↔ False
  simp

lemma distances_nonempty (A : (G : SimpleGraph V).Subgraph) :
    (SimpleGraph.edgeDistancesToBipartite A).Nonempty := by
  refine ⟨A.edgeSet.ncard, A.edgeSet, Set.Subset.rfl, ?_, rfl⟩
  rw [delete_all]
  exact ⟨SimpleGraph.Coloring.mk (fun _ => (0 : Fin 2)) (by intro u v h; cases h)⟩

lemma finite_edges (A : (G : SimpleGraph V).Subgraph) (hA : A.verts.Finite) :
    A.edgeSet.Finite := by
  let : Fintype A.verts := hA.fintype
  rw [← A.image_coe_edgeSet_coe]
  exact (Set.toFinite A.coe.edgeSet).image _

lemma edge_card_bound (A : (G : SimpleGraph V).Subgraph) (hA : A.verts.Finite) :
    A.edgeSet.ncard ≤ A.verts.ncard.choose 2 := by
  classical
  let : Fintype A.verts := hA.fintype
  calc
    A.edgeSet.ncard = (Sym2.map Subtype.val '' A.coe.edgeSet).ncard := by
      rw [A.image_coe_edgeSet_coe]
    _ ≤ A.coe.edgeSet.ncard := Set.ncard_image_le
    _ = A.coe.edgeFinset.card := Set.ncard_eq_toFinset_card' _
    _ ≤ (Fintype.card A.verts).choose 2 := SimpleGraph.card_edgeFinset_le_card_choose_two
    _ = A.verts.ncard.choose 2 := by simp

lemma min_le_edges (A : (G : SimpleGraph V).Subgraph) :
    SimpleGraph.minEdgeDistToBipartite A ≤ A.edgeSet.ncard := by
  apply Nat.sInf_le
  refine ⟨A.edgeSet, Set.Subset.rfl, ?_, rfl⟩
  rw [delete_all]
  exact ⟨SimpleGraph.Coloring.mk (fun _ => (0 : Fin 2)) (by intro u v h; cases h)⟩

lemma distances_bounded (G : SimpleGraph V) (n : ℕ) :
    BddAbove (G.subgraphEdgeDistsToBipartite n) := by
  refine ⟨n.choose 2, ?_⟩
  rintro k ⟨A, hAn, hA, rfl⟩
  simpa [hAn] using (min_le_edges A).trans (edge_card_bound A hA)

lemma bipartizing_edges_of_local_bound (G : SimpleGraph V) (f : ℕ → ℕ)
    (h : ∀ n, G.maxSubgraphEdgeDistToBipartite n ≤ f n)
    (A : G.Subgraph) (hA : A.verts.Finite) :
    ∃ E : Set (Sym2 V), E ⊆ A.edgeSet ∧ E.Finite ∧
      (A.deleteEdges E).coe.IsBipartite ∧ E.ncard ≤ f A.verts.ncard := by
  obtain ⟨E, hE, hB, hc⟩ := Nat.sInf_mem (distances_nonempty A)
  refine ⟨E, hE, (finite_edges A hA).subset hE, hB, ?_⟩
  have hmin : SimpleGraph.minEdgeDistToBipartite A ≤
      G.maxSubgraphEdgeDistToBipartite A.verts.ncard :=
    le_csSup (distances_bounded G _) ⟨A, rfl, hA, rfl⟩
  exact hc.trans_le (hmin.trans (h _))

end BipartizationBound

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
  obtain ⟨V, G, htop, hbound⟩ :=
    h Erdos74Proof.slowBudget Erdos74Proof.slowBudget_tendsto
  have hsmall : Erdos74Proof.SmallBipartizations G Erdos74Proof.witnessBound :=
    Erdos74Proof.smallBipartizations_of_slowBudget
      (Erdos74.BipartizationBound.bipartizing_edges_of_local_bound G _ hbound)
  have hcolor : G.Colorable 3 :=
    Erdos74Proof.colorable_three_of_smallBipartizations G hsmall
  exact (SimpleGraph.chromaticNumber_ne_top_iff_exists.mpr ⟨3, hcolor⟩) htop
