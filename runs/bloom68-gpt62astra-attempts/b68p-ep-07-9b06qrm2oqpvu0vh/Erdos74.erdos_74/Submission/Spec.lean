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

/-- Deleting every edge is always a candidate for the infimum. -/
private theorem delete_all_candidate {G : SimpleGraph V} (A : G.Subgraph) :
    A.edgeSet.ncard ∈ SimpleGraph.edgeDistancesToBipartite A := by
  refine ⟨A.edgeSet, subset_rfl, ⟨Coloring.mk (fun _ => (0 : Fin 2)) ?_⟩, rfl⟩
  intro x y hxy
  have hh : A.Adj x y ∧ s((x : V), (y : V)) ∉ A.edgeSet := hxy
  exact (hh.2 (Subgraph.mem_edgeSet.mpr hh.1)).elim

/-- All possible edges are unordered pairs of vertices from the finite vertex set. -/
private theorem finite_edge_bound {G : SimpleGraph V} (A : G.Subgraph) (hA : A.verts.Finite) :
    A.edgeSet.Finite ∧ A.edgeSet.ncard ≤ (A.verts.ncard + 1).choose 2 := by
  let P := hA.toFinset.sym2
  have hsub : A.edgeSet ⊆ (P : Set (Sym2 V)) := by
    intro e he
    exact Finset.mem_sym2_iff.mpr fun v hv =>
      hA.mem_toFinset.mpr (Subgraph.mem_verts_of_mem_edge he hv)
  refine ⟨P.finite_toSet.subset hsub, ?_⟩
  calc
    A.edgeSet.ncard ≤ (P : Set (Sym2 V)).ncard := Set.ncard_le_ncard hsub P.finite_toSet
    _ = _ := by rw [Set.ncard_coe_finset, Set.ncard_eq_toFinset_card A.verts hA, Finset.card_sym2]

private theorem bddAbove_dists (G : SimpleGraph V) (n : ℕ) :
    BddAbove (G.subgraphEdgeDistsToBipartite n) := by
  refine ⟨(n + 1).choose 2, ?_⟩
  rintro k ⟨A, hAn, hA, rfl⟩
  exact (Nat.sInf_le (delete_all_candidate A)).trans (hAn ▸ (finite_edge_bound A hA).2)

/-- Apply the maximum bound to the subgraph induced on a finset and take a
minimizing deletion set. The coloring can be extended arbitrarily off the finset. -/
private theorem localDel_of_bound {G : SimpleGraph V} {f : ℕ → ℕ}
    (hf : ∀ n, G.maxSubgraphEdgeDistToBipartite n ≤ f n) (s : Finset V) :
    E74Proof.LocalDel G s (f s.card) := by
  classical
  let A := (⊤ : G.Subgraph).induce (s : Set V)
  have hfin : A.verts.Finite := s.finite_toSet
  have hcard : A.verts.ncard = s.card := Set.ncard_coe_finset s
  have hmax : SimpleGraph.minEdgeDistToBipartite A ≤ G.maxSubgraphEdgeDistToBipartite s.card :=
    le_csSup (bddAbove_dists G s.card) ⟨A, hcard, hfin, rfl⟩
  have hmin : SimpleGraph.minEdgeDistToBipartite A ∈ SimpleGraph.edgeDistancesToBipartite A :=
    Nat.sInf_mem ⟨_, delete_all_candidate A⟩
  obtain ⟨E, hEA, hbip, hE⟩ := hmin
  have hEF : E.Finite := (finite_edge_bound A hfin).1.subset hEA
  refine ⟨hEF.toFinset, ?_, ?_⟩
  · rw [← Set.ncard_eq_toFinset_card E hEF]
    exact hE.le.trans (hmax.trans (hf s.card))
  · obtain ⟨c⟩ := hbip
    refine ⟨fun v => if hv : v ∈ s then c ⟨v, hv⟩ else 0, ?_⟩
    intro x y hx hy hxy
    have h := deleteEdges_adj.mp hxy
    have ha : (A.deleteEdges E).coe.Adj ⟨x, hx⟩ ⟨y, hy⟩ :=
      ⟨⟨hx, hy, h.1⟩, fun he => h.2 (hEF.mem_toFinset.mpr he)⟩
    simpa only [dif_pos hx, dif_pos hy] using c.valid ha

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
  obtain ⟨V, G, hinf, hG⟩ := h E74Proof.budget E74Proof.budget_tendsto
  have hc := E74Proof.colorable_of_budget G (Erdos74.localDel_of_bound hG)
  exact (chromaticNumber_ne_top_iff_exists.mpr ⟨4, hc⟩) hinf
