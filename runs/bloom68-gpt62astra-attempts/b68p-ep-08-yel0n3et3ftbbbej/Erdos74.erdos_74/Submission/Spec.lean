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

namespace Erdos74Proof

open SimpleGraph Erdos74.SimpleGraph

lemma localRepair_of_profile {V : Type*} (G : SimpleGraph V) (f : ℕ → ℕ)
    (h : ∀ n, Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite G n ≤ f n)
    (s : Finset V) : LocalRepair G s (f s.card) := by
  classical
  -- Deleting every edge leaves a graph with a constant two-coloring.
  have allEdges (A : G.Subgraph) : A.edgeSet.ncard ∈ edgeDistancesToBipartite A := by
    refine ⟨A.edgeSet, Set.Subset.rfl, ⟨Coloring.mk (fun _ ↦ 0) ?_⟩, rfl⟩
    intro x y hxy
    exact (hxy.2 hxy.1).elim
  -- Count edges on the vertex subtype, even when V is infinite.
  have edgeBound (A : G.Subgraph) (hv : A.verts.Finite) :
      A.edgeSet.Finite ∧ A.edgeSet.ncard ≤ A.verts.ncard.choose 2 := by
    let := hv.fintype
    have he : A.coe.edgeSet.Finite := Set.toFinite _
    rw [← A.image_coe_edgeSet_coe]
    refine ⟨he.image _, (Set.ncard_image_le he).trans ?_⟩
    calc
      A.coe.edgeSet.ncard = A.coe.edgeFinset.card := Set.ncard_eq_toFinset_card' _
      _ ≤ (Fintype.card A.verts).choose 2 := card_edgeFinset_le_card_choose_two
      _ = _ := by rw [Set.fintypeCard_eq_ncard]
  have bounded (n : ℕ) : BddAbove (subgraphEdgeDistsToBipartite G n) := by
    refine ⟨n.choose 2, ?_⟩
    rintro _ ⟨A, hn, hv, rfl⟩
    rw [← hn]
    exact (Nat.sInf_le (allEdges A)).trans (edgeBound A hv).2

  let A := (⊤ : G.Subgraph).induce (s : Set V)
  have hv : A.verts.Finite := s.finite_toSet
  have hm : minEdgeDistToBipartite A ∈ subgraphEdgeDistsToBipartite G s.card :=
    ⟨A, Set.ncard_coe_finset s, hv, rfl⟩
  have hmin : minEdgeDistToBipartite A ≤ f s.card := (le_csSup (bounded _) hm).trans (h _)
  have attained : minEdgeDistToBipartite A ∈ edgeDistancesToBipartite A :=
    Nat.sInf_mem ⟨_, allEdges A⟩
  obtain ⟨E, hEA, ⟨c⟩, hc⟩ := attained
  have hE : E.Finite := (edgeBound A hv).1.subset hEA
  refine ⟨hE.toFinset, ?_, fun x ↦ if hx : x ∈ s then c ⟨x, hx⟩ else 0, ?_⟩
  · rw [← Set.ncard_eq_toFinset_card E hE, hc]
    exact hmin
  · intro x y hx hy hxy
    simp only [dif_pos hx, dif_pos hy]
    rw [hE.coe_toFinset, deleteEdges_adj] at hxy
    exact c.valid ⟨⟨hx, hy, hxy.1⟩, hxy.2⟩

end Erdos74Proof

open Erdos74Proof in
theorem Erdos74.erdos_74.disproof : ¬ (type_of% @Erdos74.erdos_74) := by
  intro h
  obtain ⟨V, G, hinf, hbound⟩ := h budget tendsto_budget
  have hc := colorable_of_budget G (localRepair_of_profile G budget hbound)
  exact (chromaticNumber_ne_top_iff_exists.mpr ⟨4, hc⟩) hinf
