import FormalConjecturesUtil
import Submission.SlowBudget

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

/-
The counterexample is the explicit divergent function `SlowBudget.slow`.
The lemmas below connect the extrema in the problem's definitions with the
hereditary deletion budget used in the five-color theorem. In particular,
the natural-number supremum is genuinely bounded; no default value for an
unbounded supremum is used.
-/

namespace Counterexample

variable {G : _root_.SimpleGraph V}

lemma delete_all_bipartite (A : G.Subgraph) :
    (A.deleteEdges A.edgeSet).coe.IsBipartite := by
  refine ⟨_root_.SimpleGraph.Coloring.mk (fun _ ↦ (0 : Fin 2)) ?_⟩
  intro a b hab
  exact (hab.2 hab.1).elim

lemma edgeDistances_nonempty (A : G.Subgraph) :
    (SimpleGraph.edgeDistancesToBipartite A).Nonempty :=
  ⟨_, A.edgeSet, subset_rfl, delete_all_bipartite A, rfl⟩

lemma min_attained (A : G.Subgraph) :
    ∃ E : Set (Sym2 V), E ⊆ A.edgeSet ∧
      (A.deleteEdges E).coe.IsBipartite ∧
      E.ncard = SimpleGraph.minEdgeDistToBipartite A := by
  obtain ⟨E, hE, hb, hc⟩ := Nat.sInf_mem (edgeDistances_nonempty A)
  exact ⟨E, hE, hb, hc⟩

lemma min_le_edges (A : G.Subgraph) :
    SimpleGraph.minEdgeDistToBipartite A ≤ A.edgeSet.ncard :=
  Nat.sInf_le ⟨A.edgeSet, subset_rfl, delete_all_bipartite A, rfl⟩

lemma edge_ncard_le_choose (A : G.Subgraph) (hA : A.verts.Finite) :
    A.edgeSet.ncard ≤ A.verts.ncard.choose 2 := by
  classical
  let := hA.fintype
  rw [← A.image_coe_edgeSet_coe,
    Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)]
  simpa only [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card,
    _root_.SimpleGraph.card_edgeSet]
    using (_root_.SimpleGraph.card_edgeFinset_le_card_choose_two (G := A.coe))

lemma subgraphDists_bddAbove (G : _root_.SimpleGraph V) (n : ℕ) :
    BddAbove (SimpleGraph.subgraphEdgeDistsToBipartite G n) := by
  refine ⟨n.choose 2, ?_⟩
  rintro k ⟨A, hcard, hfin, rfl⟩
  exact (min_le_edges A).trans
    ((edge_ncard_le_choose A hfin).trans_eq (congrArg (fun m ↦ m.choose 2) hcard))

lemma min_le_max (A : G.Subgraph) (hA : A.verts.Finite) :
    SimpleGraph.minEdgeDistToBipartite A ≤
      SimpleGraph.maxSubgraphEdgeDistToBipartite G A.verts.ncard :=
  le_csSup (subgraphDists_bddAbove G _) ⟨A, rfl, hA, rfl⟩

/-- The stated maximum-distance bound forces a proper five-coloring. -/
theorem five_colorable_of_bound (G : _root_.SimpleGraph V)
    (h : ∀ n, SimpleGraph.maxSubgraphEdgeDistToBipartite G n ≤ SlowBudget.slow n) :
    G.Colorable 5 := by
  apply SlowBudget.five_colorable_of_budget G
  intro A hA
  obtain ⟨E, hE, hb, hc⟩ := min_attained A
  exact ⟨E, hE, hb, hc.trans_le ((min_le_max A hA).trans (h _))⟩

end Counterexample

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
  obtain ⟨V, G, hG, hb⟩ := h Erdos74.SlowBudget.slow Erdos74.SlowBudget.slow_tendsto
  have hc := (Erdos74.Counterexample.five_colorable_of_bound G hb).chromaticNumber_le
  simp [hG] at hc
