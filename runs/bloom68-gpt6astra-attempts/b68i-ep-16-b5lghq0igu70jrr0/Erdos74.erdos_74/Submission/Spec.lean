import FormalConjecturesUtil
import Submission.Result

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

/-- Deleting all edges witnesses that the set of deletion distances is nonempty. -/
private lemma all_edges_distance {G : SimpleGraph V} (A : G.Subgraph) :
    A.edgeSet.ncard ∈ SimpleGraph.edgeDistancesToBipartite A := by
  refine ⟨A.edgeSet, Set.Subset.rfl, ?_, rfl⟩
  refine ⟨SimpleGraph.Coloring.mk (fun _ => (0 : Fin 2)) ?_⟩
  intro v w h
  exact False.elim (h.2 h.1)

private lemma finite_subgraph_edges {G : SimpleGraph V} (A : G.Subgraph)
    (h : A.verts.Finite) : A.edgeSet.Finite := by
  let : Fintype A.verts := h.fintype
  rw [← A.image_coe_edgeSet_coe]
  exact (Set.toFinite A.coe.edgeSet).image _

/-- The natural-number supremum in the specification is bounded. -/
private lemma edge_distances_bounded (G : SimpleGraph V) (n : ℕ) :
    BddAbove (SimpleGraph.subgraphEdgeDistsToBipartite G n) := by
  classical
  refine ⟨n.choose 2, ?_⟩
  rintro _ ⟨A, hn, hf, rfl⟩
  let : Fintype A.verts := hf.fintype
  calc
    SimpleGraph.minEdgeDistToBipartite A ≤ A.edgeSet.ncard :=
      Nat.sInf_le (all_edges_distance A)
    _ = (Sym2.map Subtype.val '' A.coe.edgeSet).ncard := by
      rw [A.image_coe_edgeSet_coe]
    _ ≤ A.coe.edgeSet.ncard := Set.ncard_image_le
    _ = A.coe.edgeFinset.card := by
      simp [SimpleGraph.edgeFinset, Set.ncard_eq_toFinset_card']
    _ ≤ (Fintype.card A.verts).choose 2 := A.coe.card_edgeFinset_le_card_choose_two
    _ = n.choose 2 := by rw [Set.fintypeCard_eq_ncard, hn]

/-- The numerical bound in the question supplies finite edge deletions on every
finite induced vertex set. -/
private lemma hasBound_of_max_bound (G : SimpleGraph V) (f : ℕ → ℕ)
    (h : ∀ n, G.maxSubgraphEdgeDistToBipartite n ≤ f n) :
    Erdos74Proof.HasBound G f := by
  classical
  intro U
  let A : G.Subgraph := (⊤ : G.Subgraph).induce (U : Set V)
  have hf : A.verts.Finite := U.finite_toSet
  have hmin : SimpleGraph.minEdgeDistToBipartite A ≤ f U.card := by
    have hm : SimpleGraph.minEdgeDistToBipartite A ≤
        G.maxSubgraphEdgeDistToBipartite U.card := by
      apply le_csSup (edge_distances_bounded G U.card)
      exact ⟨A, by simp [A], hf, rfl⟩
    exact hm.trans (h U.card)
  obtain ⟨E, hE, hB, hcard⟩ :=
    Nat.sInf_mem (show (SimpleGraph.edgeDistancesToBipartite A).Nonempty from
      ⟨_, all_edges_distance A⟩)
  have hEf : E.Finite := (finite_subgraph_edges A hf).subset hE
  refine ⟨hEf.toFinset, ?_, ?_⟩
  · rw [← Set.ncard_eq_toFinset_card E hEf, hcard]
    exact hmin
  · apply SimpleGraph.Colorable.of_hom (G' := (A.deleteEdges E).coe) ?_ hB
    refine ⟨fun v => ⟨v.val, v.property⟩, ?_⟩
    intro v w hvw
    have hadj := SimpleGraph.deleteEdges_adj.mp hvw
    refine ⟨⟨v.property, w.property, hadj.1⟩, ?_⟩
    change s(v.val, w.val) ∉ E
    simpa only [Set.Finite.coe_toFinset, Function.Embedding.subtype_apply] using hadj.2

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
  obtain ⟨V, G, hchrom, hbound⟩ :=
    h Erdos74Proof.counterProfile Erdos74Proof.counterProfile_tendsto
  have hc := Erdos74Proof.colorable_four_of_counterProfile G
    (Erdos74.hasBound_of_max_bound G Erdos74Proof.counterProfile hbound)
  have hle := hc.chromaticNumber_le
  rw [hchrom] at hle
  norm_cast at hle
