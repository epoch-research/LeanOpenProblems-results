import FormalConjecturesUtil
import Submission.Branch
import Submission.Layers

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

namespace Erdos74.Negative

variable {V : Type*} {G : SimpleGraph V}

/-- Deleting every edge of a subgraph is always an admissible choice. -/
private theorem all_edges_admissible (A : G.Subgraph) :
    A.edgeSet.ncard ∈ SimpleGraph.edgeDistancesToBipartite A := by
  refine ⟨A.edgeSet, Set.Subset.rfl, ?_, rfl⟩
  refine ⟨SimpleGraph.Coloring.mk (fun _ ↦ (0 : Fin 2)) ?_⟩
  intro v w hadj
  have h : A.Adj v w ∧ s((v : V), (w : V)) ∉ A.edgeSet := hadj
  exact (h.2 h.1).elim

private theorem finite_edges_bound (A : G.Subgraph) (h : A.verts.Finite) :
    A.edgeSet.Finite ∧ A.edgeSet.ncard ≤ Nat.choose (A.verts.ncard + 1) 2 := by
  classical
  let s := h.toFinset
  have hsub : A.edgeSet ⊆ (↑s.sym2 : Set (Sym2 V)) := by
    intro e he
    apply Finset.mem_sym2_iff.mpr
    intro v hv
    exact h.mem_toFinset.mpr (A.mem_verts_of_mem_edge he hv)
  refine ⟨s.sym2.finite_toSet.subset hsub, ?_⟩
  calc A.edgeSet.ncard ≤ (↑s.sym2 : Set (Sym2 V)).ncard := Set.ncard_le_ncard hsub s.sym2.finite_toSet
       _ = Nat.choose (A.verts.ncard + 1) 2 := by
         rw [Set.ncard_coe_finset, Finset.card_sym2, Set.ncard_eq_toFinset_card _ h]

private theorem distances_bdd (G : SimpleGraph V) (n : ℕ) :
    BddAbove (SimpleGraph.subgraphEdgeDistsToBipartite G n) := by
  refine ⟨Nat.choose (n + 1) 2, ?_⟩
  rintro _ ⟨A, rfl, hfin, rfl⟩
  exact (Nat.sInf_le (all_edges_admissible A)).trans (finite_edges_bound A hfin).2

/-- Unpack the extrema in the question on the subgraph induced by a given finite set. -/
private theorem getLocal (G : SimpleGraph V) (f : ℕ → ℕ)
    (hbound : ∀ n, SimpleGraph.maxSubgraphEdgeDistToBipartite G n ≤ f n) (s : Finset V) :
    ∃ E : Finset (Sym2 V), E.card ≤ f s.card ∧
      ((G.deleteEdges (E : Set (Sym2 V))).induce (s : Set V)).Colorable 2 := by
  classical
  let A := (⊤ : G.Subgraph).induce (s : Set V)
  have hs : A.verts.ncard = s.card := Set.ncard_coe_finset s
  have hmem : SimpleGraph.minEdgeDistToBipartite A ∈
      SimpleGraph.subgraphEdgeDistsToBipartite G s.card := ⟨A, hs, s.finite_toSet, rfl⟩
  have hle : SimpleGraph.minEdgeDistToBipartite A ≤ f s.card :=
    (le_csSup (distances_bdd G s.card) hmem).trans (hbound _)
  have hmin : SimpleGraph.minEdgeDistToBipartite A ∈ SimpleGraph.edgeDistancesToBipartite A :=
    Nat.sInf_mem ⟨_, all_edges_admissible A⟩
  obtain ⟨E, hsub, ⟨col⟩, hsize⟩ := hmin
  have hfin : E.Finite := (finite_edges_bound A s.finite_toSet).1.subset hsub
  refine ⟨hfin.toFinset, ?_, ?_⟩
  · rw [← Set.ncard_eq_toFinset_card _ hfin, hsize]
    exact hle
  · rw [Set.Finite.coe_toFinset]
    refine ⟨SimpleGraph.Coloring.mk (fun v ↦ col v) ?_⟩
    intro a b hab
    apply col.valid
    have hdel := SimpleGraph.deleteEdges_adj.mp hab
    exact ⟨⟨a.property, b.property, hdel.1⟩, hdel.2⟩

end Erdos74.Negative

theorem Erdos74.erdos_74.disproof : ¬ (type_of% @Erdos74.erdos_74) := by
  classical
  intro h
  let r := Erdos74.Negative.radius
  obtain ⟨V, G, htop, hb⟩ := h (Erdos74.slowFunction r) (Erdos74.tendsto_slowFunction r)
  have h4 : G.Colorable 4 := by
    apply Erdos74.Negative.colorable_of_short
    intro i
    apply Erdos74.localToShort G (r i) i
    intro s hs
    obtain ⟨E, hE, hc⟩ := Erdos74.Negative.getLocal G _ hb s
    exact ⟨E, hE.trans (Erdos74.slowFunction_le r i s.card hs), hc⟩
  exact (SimpleGraph.chromaticNumber_ne_top_iff_exists.mpr ⟨4, h4⟩) htop
