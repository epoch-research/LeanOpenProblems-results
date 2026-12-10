import FormalConjecturesUtil
import Submission.Layering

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
open SimpleGraph Erdos74
universe u
variable {V : Type u}

lemma all_edges_witness {G : SimpleGraph V} (A : G.Subgraph) :
    A.edgeSet.ncard ∈ SimpleGraph.edgeDistancesToBipartite A := by
  refine ⟨_, Set.Subset.rfl, ?_, rfl⟩
  rw [SimpleGraph.Subgraph.coe_deleteEdges_eq, ← SimpleGraph.Subgraph.edgeSet_coe,
    SimpleGraph.deleteEdges_edgeSet, sdiff_self]
  exact ⟨.mk (fun _ ↦ 0) (by simp)⟩

lemma edgeSet_ncard_le {G : SimpleGraph V} (A : G.Subgraph) (hA : A.verts.Finite) :
    A.edgeSet.ncard ≤ A.verts.ncard.choose 2 := by
  classical
  let _ := hA.fintype
  rw [← A.image_coe_edgeSet_coe]
  refine (Set.ncard_image_le (s := A.coe.edgeSet)).trans ?_
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, SimpleGraph.card_edgeSet,
    ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  exact A.coe.card_edgeFinset_le_card_choose_two

/-- Extract an actual deletion set for a finite subgraph from the extremal profile.
Deleting all edges witnesses nonemptiness of the infimum, and `n.choose 2` bounds
the set in the supremum. -/
lemma profile_extract {G : SimpleGraph V} {f : ℕ → ℕ}
    (h : ∀ n, G.maxSubgraphEdgeDistToBipartite n ≤ f n) (A : G.Subgraph) (hA : A.verts.Finite) :
    ∃ E : Finset (Sym2 V), ↑E ⊆ A.edgeSet ∧ E.card ≤ f A.verts.ncard ∧ (A.deleteEdges E).coe.IsBipartite := by
  classical
  let n := A.verts.ncard
  have bdd : BddAbove (G.subgraphEdgeDistsToBipartite n) := by
    refine ⟨n.choose 2, ?_⟩
    rintro k ⟨X, hn, hfin, rfl⟩
    exact (Nat.sInf_le (all_edges_witness X)).trans (hn ▸ edgeSet_ncard_le X hfin)
  have hm : SimpleGraph.minEdgeDistToBipartite A ≤ f n :=
    (le_csSup bdd (show SimpleGraph.minEdgeDistToBipartite A ∈ G.subgraphEdgeDistsToBipartite n from
      ⟨A, rfl, hA, rfl⟩)).trans (h n)
  obtain ⟨E, he, hc, hcard⟩ := Nat.sInf_mem ⟨_, all_edges_witness A⟩
  have hfin : E.Finite := by
    apply Set.Finite.subset _ he
    let _ := hA.fintype
    rw [← A.image_coe_edgeSet_coe]
    exact (Set.toFinite _).image _
  refine ⟨hfin.toFinset, by simpa, ?_, by rw [Set.Finite.coe_toFinset]; exact hc⟩
  rw [← Set.ncard_eq_toFinset_card _ hfin, hcard]
  exact hm

/-- Apply the profile bound to the subgraph induced by a given finset. -/
lemma cut_on_set {V : Type*} {G : SimpleGraph V} {f : ℕ → ℕ}
    (hyp : ∀ n, Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite G n ≤ f n) (s : Finset V) :
    ∃ D : Finset (Sym2 V), D.card ≤ f s.card ∧ ((G.deleteEdges (D : Set _)).induce (s : Set V)).Colorable 2 := by
  classical
  let A := (⊤ : G.Subgraph).induce (s : Set V)
  obtain ⟨E,_,hcard,hcolor⟩ := Erdos74.profile_extract hyp A s.finite_toSet
  refine ⟨E,by simpa [A] using hcard, ?_⟩
  refine hcolor.of_hom ⟨fun x ↦ ⟨x.1,x.2⟩, ?_⟩
  intro x y hxy
  exact Subgraph.deleteEdges_adj _ _ _ |>.mpr ⟨⟨x.property,y.property,(deleteEdges_adj.mp hxy).1⟩,(deleteEdges_adj.mp hxy).2⟩

end Erdos74

open Erdos74Layering in
theorem Erdos74.erdos_74.disproof : ¬ (type_of% @Erdos74.erdos_74) := by
  intro h
  obtain ⟨V,G,hc,hp⟩ := h budget budget_diverges
  have getCut (i : ℕ) := choose_cut G i (R i) (fun S hs ↦ by
    obtain ⟨D,hD,hb⟩ := Erdos74.cut_on_set hp S
    exact ⟨D,hD.trans (budget_le hs),hb⟩)
  choose D hD hO using getCut
  exact (chromaticNumber_ne_top_iff_exists.mpr ⟨4,force_four G D hD hO⟩) hc
