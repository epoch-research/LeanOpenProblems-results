import FormalConjecturesUtil
import Submission.Obstruction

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

/-- Deleting the entire edge set always supplies a candidate in the infimum. -/
private lemma delete_all_candidate {G : SimpleGraph V} (A : G.Subgraph) :
    A.edgeSet.ncard ∈ SimpleGraph.edgeDistancesToBipartite A := by
  refine ⟨A.edgeSet, Set.Subset.rfl, ?_, rfl⟩
  rw [Subgraph.coe_deleteEdges_eq, ← Subgraph.edgeSet_coe, SimpleGraph.deleteEdges_edgeSet,
    sdiff_self]
  exact (colorable_one_iff.mpr rfl).mono (by decide : 1 ≤ 2)

private lemma finite_edgeSet_of_verts {G : SimpleGraph V} (A : G.Subgraph)
    (hf : A.verts.Finite) : A.edgeSet.Finite := by
  let : Fintype A.verts := hf.fintype
  rw [← A.image_coe_edgeSet_coe]
  exact (A.coe.edgeSet.toFinite).image _

/-- The supremum at fixed order is bounded: no repair needs more than all the edges. -/
private lemma profile_bdd (G : SimpleGraph V) (n : ℕ) :
    BddAbove (G.subgraphEdgeDistsToBipartite n) := by
  classical
  refine ⟨n.choose 2, ?_⟩
  rintro _ ⟨A, rfl, hf, rfl⟩
  apply (Nat.sInf_le (delete_all_candidate A)).trans
  let : Fintype A.verts := hf.fintype
  rw [← A.image_coe_edgeSet_coe, Set.ncard_image_of_injective _
    (Sym2.map.injective Subtype.val_injective)]
  simpa only [SimpleGraph.edgeFinset_card, Set.fintypeCard_eq_ncard] using
    A.coe.card_edgeFinset_le_card_choose_two

/-- Apply the bound in the question to the induced subgraph on the chosen vertices,
then take a minimizing repair and extend its coloring off the vertex set. -/
private lemma repairs_of_profile (G : SimpleGraph V) {f : ℕ → ℕ}
    (h : ∀ n, G.maxSubgraphEdgeDistToBipartite n ≤ f n) (t : Finset V) :
    ∃ E : Finset (Sym2 V), E.card ≤ f t.card ∧
      E74.BipOn (G.deleteEdges (E : Set (Sym2 V))) (t : Set V) := by
  classical
  let A := (⊤ : G.Subgraph).induce (t : Set V)
  have hm : SimpleGraph.minEdgeDistToBipartite A ≤ G.maxSubgraphEdgeDistToBipartite t.card :=
    le_csSup (profile_bdd G t.card) ⟨A, Set.ncard_coe_finset t, t.finite_toSet, rfl⟩
  obtain ⟨D, hD, ⟨c⟩, hd⟩ := Nat.sInf_mem ⟨_, delete_all_candidate A⟩
  have hfin := (finite_edgeSet_of_verts A t.finite_toSet).subset hD
  refine ⟨hfin.toFinset, ?_, ?_⟩
  · rw [← Set.ncard_eq_toFinset_card D hfin, hd]
    exact hm.trans (h t.card)
  · rw [hfin.coe_toFinset]
    refine ⟨fun x => if hx : x ∈ t then c ⟨x, hx⟩ else 0, ?_⟩
    intro x y hx hy hxy
    change x ∈ t at hx
    change y ∈ t at hy
    simp only [dif_pos hx, dif_pos hy]
    have he := SimpleGraph.deleteEdges_adj.mp hxy
    exact c.valid (show (A.deleteEdges D).coe.Adj ⟨x, hx⟩ ⟨y, hy⟩ from
      ⟨⟨hx, hy, he.1⟩, he.2⟩)

end Erdos74

theorem Erdos74.erdos_74.disproof : ¬ (type_of% @Erdos74.erdos_74) := by
  intro h
  obtain ⟨f, hf, hobstruct⟩ := E74.exists_obstructing_budget
  obtain ⟨V, G, htop, hprofile⟩ := h f hf
  exact hobstruct G (Erdos74.repairs_of_profile G hprofile) htop
