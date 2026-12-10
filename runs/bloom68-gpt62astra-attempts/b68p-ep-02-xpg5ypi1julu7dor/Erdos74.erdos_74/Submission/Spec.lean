import FormalConjecturesUtil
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

private lemma edgeSet_ncard_mem_distances {G : _root_.SimpleGraph V} (A : G.Subgraph) :
    A.edgeSet.ncard ∈ SimpleGraph.edgeDistancesToBipartite A := by
  refine ⟨A.edgeSet, Set.Subset.rfl, ?_, rfl⟩
  exact ⟨Coloring.mk (fun _ ↦ 0) fun h ↦ (h.2 h.1).elim⟩

private lemma edgeSet_subset_verts_sym2 {G : _root_.SimpleGraph V} (A : G.Subgraph)
    (hA : A.verts.Finite) : A.edgeSet ⊆ (hA.toFinset.sym2 : Set (Sym2 V)) := by
  intro e he
  exact Finset.mem_sym2_iff.mpr fun _ hv ↦
    hA.mem_toFinset.mpr (Subgraph.mem_verts_of_mem_edge he hv)

private lemma subgraphEdgeDists_bddAbove (G : _root_.SimpleGraph V) (n : ℕ) :
    BddAbove (G.subgraphEdgeDistsToBipartite n) := by
  refine ⟨(n + 1).choose 2, ?_⟩
  rintro _ ⟨A, hcard, hfin, rfl⟩
  calc
    SimpleGraph.minEdgeDistToBipartite A ≤ A.edgeSet.ncard :=
      Nat.sInf_le (edgeSet_ncard_mem_distances A)
    _ ≤ (hfin.toFinset.sym2 : Set (Sym2 V)).ncard :=
      Set.ncard_le_ncard (edgeSet_subset_verts_sym2 A hfin) hfin.toFinset.sym2.finite_toSet
    _ = (n + 1).choose 2 := by
      rw [Set.ncard_coe_finset, Finset.card_sym2, ← Set.ncard_eq_toFinset_card _ hfin, hcard]

/-- On a finite vertex set, the profile bounds a cut admitting a local two-coloring. -/
theorem exists_cut_le_profile (G : _root_.SimpleGraph V) (X : Finset V) :
    ∃ T : Finset (Sym2 V), T.card ≤ G.maxSubgraphEdgeDistToBipartite X.card ∧
      Erdos74Aux.BipOn (G.deleteEdges (T : Set _)) (X : Set V) := by
  classical
  let A := (⊤ : G.Subgraph).induce (X : Set V)
  have hfin : A.verts.Finite := X.finite_toSet
  have hle : SimpleGraph.minEdgeDistToBipartite A ≤ G.maxSubgraphEdgeDistToBipartite X.card :=
    le_csSup (subgraphEdgeDists_bddAbove G X.card) ⟨A, Set.ncard_coe_finset X, hfin, rfl⟩
  have hmin : SimpleGraph.minEdgeDistToBipartite A ∈ SimpleGraph.edgeDistancesToBipartite A :=
    Nat.sInf_mem ⟨_, edgeSet_ncard_mem_distances A⟩
  obtain ⟨E, hE, ⟨c⟩, hcard⟩ := hmin
  have hEfin : E.Finite :=
    hfin.toFinset.sym2.finite_toSet.subset (hE.trans (edgeSet_subset_verts_sym2 A hfin))
  refine ⟨hEfin.toFinset, ?_, ?_⟩
  · rwa [← Set.ncard_eq_toFinset_card E hEfin, hcard]
  · rw [hEfin.coe_toFinset]
    refine ⟨fun v ↦ if h : v ∈ (X : Set V) then c ⟨v, h⟩ else 0, ?_⟩
    intro x y hx hy hxy
    simp only [dif_pos hx, dif_pos hy]
    obtain ⟨hadj, hnot⟩ := deleteEdges_adj.mp hxy
    apply c.valid
    exact ⟨⟨hx, hy, hadj⟩, hnot⟩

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
  obtain ⟨f, hf, hslow⟩ := Erdos74Aux.slow_sequence Erdos74Aux.testBudget
  obtain ⟨V, G, hχ, hG⟩ := h f hf
  refine Erdos74Aux.ne_top_of_local_cuts G ?_ hχ
  intro i X hX
  obtain ⟨T, hT, hcol⟩ := Erdos74.exists_cut_le_profile G X
  exact ⟨T, hT.trans ((hG X.card).trans (hslow i X.card hX)), hcol⟩
