import FormalConjecturesUtil
import Submission.Consequence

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

/- The following lemmas connect the specification's extrema to finite edge-deletion
witnesses. In particular, the supremum is bounded: a finite subgraph has at most
`n.choose 2` edges. -/

variable {G : SimpleGraph V}

private theorem deletion_distances_nonempty (A : G.Subgraph) :
    (SimpleGraph.edgeDistancesToBipartite A).Nonempty := by
  refine ⟨A.edgeSet.ncard, A.edgeSet, Set.Subset.rfl, ?_, rfl⟩
  refine ⟨Coloring.mk (fun _ => (0 : Fin 2)) ?_⟩
  intro v w h
  exact (h.2 h.1).elim

private theorem min_distance_le_iff (A : G.Subgraph) (k : ℕ) :
    SimpleGraph.minEdgeDistToBipartite A ≤ k ↔
      ∃ E : Set (Sym2 V), E ⊆ A.edgeSet ∧
        (A.deleteEdges E).coe.IsBipartite ∧ E.ncard ≤ k := by
  constructor
  · intro h
    obtain ⟨E, hE, hB, hcard⟩ := Nat.sInf_mem (deletion_distances_nonempty A)
    exact ⟨E, hE, hB, hcard.symm ▸ h⟩
  · rintro ⟨E, hE, hB, hk⟩
    exact (Nat.sInf_le (s := SimpleGraph.edgeDistancesToBipartite A)
      ⟨E, hE, hB, rfl⟩).trans hk

private theorem finite_edgeSet (A : G.Subgraph) (hA : A.verts.Finite) :
    A.edgeSet.Finite := by
  let _ := hA.to_subtype
  rw [← A.image_coe_edgeSet_coe]
  exact (Set.toFinite A.coe.edgeSet).image _

private theorem edgeSet_card_bound (A : G.Subgraph) (hA : A.verts.Finite) :
    A.edgeSet.ncard ≤ A.verts.ncard.choose 2 := by
  let _ := hA.to_subtype
  calc
    A.edgeSet.ncard = (Sym2.map Subtype.val '' A.coe.edgeSet).ncard := by
      rw [A.image_coe_edgeSet_coe]
    _ ≤ A.coe.edgeSet.ncard := Set.ncard_image_le (Set.toFinite _)
    _ ≤ (Sym2.diagSetᶜ : Set (Sym2 A.verts)).ncard :=
      Set.ncard_le_ncard A.coe.edgeSet_subset_compl_diagSet
    _ = A.verts.ncard.choose 2 := by rw [Sym2.ncard_diagSet_compl, Nat.card_coe_set_eq]

private theorem distances_bounded (G : SimpleGraph V) (n : ℕ) :
    BddAbove (SimpleGraph.subgraphEdgeDistsToBipartite G n) := by
  refine ⟨n.choose 2, ?_⟩
  rintro k ⟨A, hn, hA, rfl⟩
  have hm : SimpleGraph.minEdgeDistToBipartite A ≤ A.edgeSet.ncard := by
    apply (min_distance_le_iff A _).mpr
    refine ⟨A.edgeSet, Set.Subset.rfl, ?_, le_rfl⟩
    refine ⟨Coloring.mk (fun _ => (0 : Fin 2)) ?_⟩
    intro v w h
    exact (h.2 h.1).elim
  exact hn ▸ hm.trans (edgeSet_card_bound A hA)

private theorem deletion_of_max_bound (G : SimpleGraph V) (f : ℕ → ℕ)
    (h : ∀ n, G.maxSubgraphEdgeDistToBipartite n ≤ f n)
    (A : G.Subgraph) (hA : A.verts.Finite) :
    ∃ E : Set (Sym2 V), E ⊆ A.edgeSet ∧
      (A.deleteEdges E).coe.IsBipartite ∧ E.ncard ≤ f A.verts.ncard := by
  apply (min_distance_le_iff A _).mp
  exact (le_csSup (distances_bounded G A.verts.ncard) ⟨A, rfl, hA, rfl⟩).trans
    (h A.verts.ncard)

/-- For the explicit slowly diverging budget, the local bound implies a
three-coloring. This theorem is independent of the conjecture below. -/
theorem colorable_of_max_bound (G : SimpleGraph V)
    (h : ∀ n, G.maxSubgraphEdgeDistToBipartite n ≤ Erdos74Proof.slowBudget n) :
    G.Colorable 3 := by
  classical
  apply Erdos74Proof.colorable_of_slowBudget G
  intro s
  let A : G.Subgraph := (⊤ : G.Subgraph).induce (s : Set V)
  have hA : A.verts.Finite := s.finite_toSet
  obtain ⟨E, hE, hB, hcard⟩ := deletion_of_max_bound G Erdos74Proof.slowBudget h A hA
  have hEF : E.Finite := (finite_edgeSet A hA).subset hE
  refine ⟨hEF.toFinset, ?_, ?_⟩
  · rw [← Set.ncard_eq_toFinset_card E hEF]
    simpa [A] using hcard
  · rw [Set.Finite.coe_toFinset]
    apply (Erdos74Proof.colorOn_induce_iff (by decide)).mpr
    obtain ⟨c⟩ := hB
    refine ⟨Coloring.mk (fun v => c ⟨v.val, v.property⟩) ?_⟩
    intro v w hadj he
    have hadj' : G.Adj v.val w.val ∧ s(v.val, w.val) ∉ E :=
      SimpleGraph.deleteEdges_adj.mp hadj
    exact c.valid (show (A.deleteEdges E).coe.Adj ⟨v.val, v.property⟩ ⟨w.val, w.property⟩
      from ⟨⟨v.property, w.property, hadj'.1⟩, hadj'.2⟩) he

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
  obtain ⟨V, G, hχ, hbound⟩ :=
    h Erdos74Proof.slowBudget Erdos74Proof.slowBudget_tendsto
  have hc := Erdos74.colorable_of_max_bound G hbound
  have hle := hc.chromaticNumber_le
  rw [hχ] at hle
  exact (not_le_of_gt (ENat.natCast_lt_top 3)) hle
