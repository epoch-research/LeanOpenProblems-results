import FormalConjecturesUtil
import Submission.ForcingBudget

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

/-- Deleting every edge supplies a witness, so the natural-number infimum
in the definition of the edge distance is attained. -/
private lemma delete_all_mem {G : SimpleGraph V} (A : G.Subgraph) :
    A.edgeSet.ncard ∈ SimpleGraph.edgeDistancesToBipartite A := by
  refine ⟨A.edgeSet, Set.Subset.rfl, ⟨Coloring.mk (fun _ ↦ 0) ?_⟩, rfl⟩
  exact fun h ↦ (h.2 h.1).elim

private lemma subgraph_dists_bdd (G : SimpleGraph V) (n : ℕ) :
    BddAbove (G.subgraphEdgeDistsToBipartite n) := by
  classical
  refine ⟨n.choose 2, ?_⟩
  rintro _ ⟨A, hn, hfin, rfl⟩
  let _ := hfin.fintype
  have hmin : SimpleGraph.minEdgeDistToBipartite A ≤ A.edgeSet.ncard :=
    Nat.sInf_le (delete_all_mem A)
  refine hmin.trans ?_
  rw [← hn, ← A.image_coe_edgeSet_coe]
  refine (Set.ncard_image_le (Set.toFinite _)).trans ?_
  simpa only [Set.ncard_eq_toFinset_card', SimpleGraph.edgeFinset, Set.toFinset_card] using
    (SimpleGraph.card_edgeFinset_le_card_choose_two (G := A.coe))

/-- Apply the bound from the problem to the induced subgraph on `S`, and realize
its edge distance by an actual finite deletion set in the ambient graph. -/
private lemma local_deletions (G : SimpleGraph V) (f : ℕ → ℕ)
    (h : ∀ n, G.maxSubgraphEdgeDistToBipartite n ≤ f n) (S : Finset V) :
    ∃ E : Finset (Sym2 V), E.card ≤ f S.card ∧
      ((G.deleteEdges (E : Set (Sym2 V))).induce (S : Set V)).Colorable 2 := by
  classical
  let A := (⊤ : G.Subgraph).induce (S : Set V)
  have ha : A.verts.Finite := S.finite_toSet
  have hsup : SimpleGraph.minEdgeDistToBipartite A ≤ G.maxSubgraphEdgeDistToBipartite S.card :=
    le_csSup (subgraph_dists_bdd G S.card) ⟨A, Set.ncard_coe_finset S, ha, rfl⟩
  have hmem : SimpleGraph.minEdgeDistToBipartite A ∈ SimpleGraph.edgeDistancesToBipartite A :=
    Nat.sInf_mem ⟨_, delete_all_mem A⟩
  obtain ⟨D, hD, hb, heq⟩ := hmem
  have hf : D.Finite := by
    let _ := ha.fintype
    apply Set.Finite.subset _ hD
    rw [← A.image_coe_edgeSet_coe]
    exact (Set.toFinite A.coe.edgeSet).image _
  refine ⟨hf.toFinset, ?_, ?_⟩
  · rw [← Set.ncard_eq_toFinset_card D hf, heq]
    exact hsup.trans (h _)
  · rw [Set.Finite.coe_toFinset]
    apply hb.of_hom
    refine ⟨fun v ↦ ⟨v.val, v.property⟩, ?_⟩
    intro v w hvw
    obtain ⟨hadj, hkeep⟩ := deleteEdges_adj.mp (show (G.deleteEdges D).Adj v.val w.val from hvw)
    exact ⟨⟨v.property, w.property, hadj⟩, hkeep⟩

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
  obtain ⟨f, hf, hcolor⟩ := Erdos74.exists_forcing_budget
  obtain ⟨V, G, hinf, hdist⟩ := h f hf
  have hc := hcolor V G (Erdos74.local_deletions G f hdist)
  exact (SimpleGraph.chromaticNumber_ne_top_iff_exists.mpr ⟨4, hc⟩) hinf
