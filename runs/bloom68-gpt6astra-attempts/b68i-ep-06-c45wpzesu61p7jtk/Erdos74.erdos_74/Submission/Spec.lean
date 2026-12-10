import FormalConjecturesUtil
import Submission.Counterexample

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

namespace E74

universe u
variable {V : Type u} {G : SimpleGraph V}

private lemma finite_edgeSet (A : G.Subgraph) (hA : A.verts.Finite) :
    A.edgeSet.Finite := by
  classical
  let : Fintype A.verts := hA.fintype
  rw [← A.image_coe_edgeSet_coe]
  exact (Set.toFinite _).image _

private lemma delete_all (A : G.Subgraph) : (A.deleteEdges A.edgeSet).coe = ⊥ := by
  ext v w
  simp only [Subgraph.coe_adj, Subgraph.deleteEdges_adj, Subgraph.mem_edgeSet,
    and_not_self, bot_adj]

private lemma distance_set_nonempty (A : G.Subgraph) :
    (Erdos74.SimpleGraph.edgeDistancesToBipartite A).Nonempty := by
  refine ⟨A.edgeSet.ncard, A.edgeSet, subset_rfl, ?_, rfl⟩
  rw [delete_all]
  exact ⟨SimpleGraph.Coloring.mk (fun _ ↦ (0 : Fin 2))
    (by intro _ _ h; exact h.elim)⟩

private lemma distance_attained (A : G.Subgraph) :
    ∃ E : Set (Sym2 V), E ⊆ A.edgeSet ∧ (A.deleteEdges E).coe.IsBipartite ∧
      E.ncard = Erdos74.SimpleGraph.minEdgeDistToBipartite A := by
  have h := Nat.sInf_mem (distance_set_nonempty A)
  rcases h with ⟨E, hE, hB, hcard⟩
  exact ⟨E, hE, hB, hcard⟩

private lemma edge_ncard_le (A : G.Subgraph) (hA : A.verts.Finite) :
    A.edgeSet.ncard ≤ A.verts.ncard.choose 2 := by
  classical
  let : Fintype A.verts := hA.fintype
  calc
    A.edgeSet.ncard = A.coe.edgeSet.ncard := by
      rw [← A.image_coe_edgeSet_coe,
        Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)]
    _ = A.coe.edgeFinset.card := by
      rw [← Set.fintypeCard_eq_ncard, SimpleGraph.card_edgeSet]
    _ ≤ (Fintype.card A.verts).choose 2 :=
      SimpleGraph.card_edgeFinset_le_card_choose_two
    _ = A.verts.ncard.choose 2 := by rw [Set.fintypeCard_eq_ncard]

private lemma distance_le_edges (A : G.Subgraph) :
    Erdos74.SimpleGraph.minEdgeDistToBipartite A ≤ A.edgeSet.ncard := by
  apply Nat.sInf_le
  refine ⟨A.edgeSet, subset_rfl, ?_, rfl⟩
  rw [delete_all]
  exact ⟨SimpleGraph.Coloring.mk (fun _ ↦ (0 : Fin 2))
    (by intro _ _ h; exact h.elim)⟩

private lemma profile_bddAbove (G : SimpleGraph V) (n : ℕ) :
    BddAbove (Erdos74.SimpleGraph.subgraphEdgeDistsToBipartite G n) := by
  refine ⟨n.choose 2, ?_⟩
  rintro k ⟨A, hcard, hfin, rfl⟩
  simpa only [hcard] using (distance_le_edges A).trans (edge_ncard_le A hfin)

/-- The profile in the question supplies actual finite edge-deletion sets. -/
lemma cutBudget_of_profile (G : SimpleGraph V) (f : ℕ → ℕ)
    (h : ∀ n, Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite G n ≤ f n) :
    CutBudget G f := by
  classical
  intro s
  let A : G.Subgraph := (⊤ : G.Subgraph).induce (s : Set V)
  have hfin : A.verts.Finite := s.finite_toSet
  have hcard : A.verts.ncard = s.card := Set.ncard_coe_finset s
  have hdist : Erdos74.SimpleGraph.minEdgeDistToBipartite A ≤ f s.card := by
    apply le_trans _ (h s.card)
    exact le_csSup (profile_bddAbove G s.card) ⟨A, hcard, hfin, rfl⟩
  obtain ⟨E, hE, hB, hmin⟩ := distance_attained A
  have hEfin : E.Finite := (finite_edgeSet A hfin).subset hE
  refine ⟨hEfin.toFinset, ?_, ?_⟩
  · rw [← Set.ncard_eq_toFinset_card E hEfin, hmin]
    exact hdist
  · rw [hEfin.coe_toFinset]
    let φ : ((G.deleteEdges E).induce (s : Set V)) →g (A.deleteEdges E).coe := {
      toFun := fun v => ⟨v.val, v.property⟩
      map_rel' := by
        intro v w hvw
        change (G.deleteEdges E).Adj v.val w.val at hvw
        rw [SimpleGraph.deleteEdges_adj] at hvw
        exact ⟨⟨v.property, w.property, hvw.1⟩, hvw.2⟩ }
    exact hB.of_hom φ

end E74

theorem Erdos74.erdos_74.disproof : ¬ (type_of% @Erdos74.erdos_74) := by
  intro h
  obtain ⟨V, G, htop, hprofile⟩ := h E74.slowBudget E74.slowBudget_tendsto
  have hc := E74.colorable_six_of_slowBudget
    (E74.cutBudget_of_profile G E74.slowBudget hprofile)
  have hle := hc.chromaticNumber_le
  rw [htop] at hle
  exact (ENat.natCast_lt_top 6).not_ge hle
