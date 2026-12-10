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

/- To pass from the extremal quantity to actual deletions, first note that
deleting all edges is always feasible and gives a uniform bound at fixed order. -/

private theorem deleteAll_mem {G : SimpleGraph V} (A : G.Subgraph) :
    A.edgeSet.ncard ∈ SimpleGraph.edgeDistancesToBipartite A := by
  refine ⟨A.edgeSet, fun _ hx ↦ hx, ?_, rfl⟩
  refine ⟨Coloring.mk (fun _ ↦ (0 : Fin 2)) ?_⟩
  intro v w e
  exact (e.2 e.1).elim

private theorem edgeSet_finite_of_verts {G : SimpleGraph V} (A : G.Subgraph)
    (h : A.verts.Finite) : A.edgeSet.Finite := by
  have : Finite A.verts := h.to_subtype
  rw [← A.image_coe_edgeSet_coe]
  exact A.coe.edgeSet.toFinite.image _

private theorem distances_bounded (G : SimpleGraph V) (n : ℕ) :
    BddAbove (SimpleGraph.subgraphEdgeDistsToBipartite G n) := by
  refine ⟨(n+1).choose 2, ?_⟩
  rintro _ ⟨A, hn, hfin, rfl⟩
  have : Finite A.verts := hfin.to_subtype
  calc
    SimpleGraph.minEdgeDistToBipartite A ≤ A.edgeSet.ncard := Nat.sInf_le (deleteAll_mem A)
    _ = (Sym2.map Subtype.val '' A.coe.edgeSet).ncard := congrArg Set.ncard A.image_coe_edgeSet_coe.symm
    _ ≤ A.coe.edgeSet.ncard := Set.ncard_image_le A.coe.edgeSet.toFinite
    _ ≤ Nat.card (Sym2 A.verts) := Set.ncard_le_card _
    _ = (n+1).choose 2 := by rw [Sym2.natCard, Nat.card_coe_set_eq, hn]

/-- Extract the bounded deletion and a two-coloring on each finite induced vertex set. -/
private theorem localRepair (G : SimpleGraph V) (f : ℕ → ℕ)
    (hg : ∀ n, G.maxSubgraphEdgeDistToBipartite n ≤ f n) (s : Finset V) :
    ∃ D : Finset (Sym2 V), D.card ≤ f s.card ∧ E74.TwoOn (G.deleteEdges (D : Set _)) (s : Set V) := by
  classical
  let A := (⊤ : G.Subgraph).induce (s : Set V)
  have hfin : A.verts.Finite := s.finite_toSet
  have hmin : SimpleGraph.minEdgeDistToBipartite A ∈ SimpleGraph.subgraphEdgeDistsToBipartite G s.card :=
    ⟨A, Set.ncard_coe_finset s, hfin, rfl⟩
  have hle := (le_csSup (distances_bounded G s.card) hmin).trans (hg s.card)
  have hmem : SimpleGraph.minEdgeDistToBipartite A ∈ SimpleGraph.edgeDistancesToBipartite A :=
    Nat.sInf_mem ⟨_, deleteAll_mem A⟩
  obtain ⟨E, hEA, ⟨c⟩, hE⟩ := hmem
  have hEf : E.Finite := (edgeSet_finite_of_verts A hfin).subset hEA
  refine ⟨hEf.toFinset, ?_, ?_⟩
  · rw [← Set.ncard_eq_toFinset_card E hEf, hE]
    exact hle
  · rw [hEf.coe_toFinset]
    let b (v : V) := if hv : v ∈ s then finTwoEquiv (c ⟨v, hv⟩) else false
    refine ⟨b, ?_⟩
    intro v w hv hw e
    have he := deleteEdges_adj.mp e
    change v ∈ s at hv
    change w ∈ s at hw
    simp only [b, dif_pos hv, dif_pos hw]
    apply finTwoEquiv.injective.ne
    apply c.valid
    exact ⟨⟨hv, hw, he.1⟩, he.2⟩

end Erdos74

theorem Erdos74.erdos_74.disproof : ¬ (type_of% @Erdos74.erdos_74) := by
  intro h
  obtain ⟨V, G, hχ, hg⟩ := h E74.budget E74.budget_diverges
  have hc := E74.four_of_budget G (Erdos74.localRepair G E74.budget hg)
  exact (chromaticNumber_ne_top_iff_exists.mpr ⟨4, hc⟩) hχ
