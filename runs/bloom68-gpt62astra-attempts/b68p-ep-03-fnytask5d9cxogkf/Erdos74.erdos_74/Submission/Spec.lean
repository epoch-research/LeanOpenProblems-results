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

end Erdos74

namespace Erdos74.Obstruction

open Erdos74.SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

private lemma all_edges_work (A : G.Subgraph) : A.edgeSet.ncard ∈ edgeDistancesToBipartite A := by
  refine ⟨A.edgeSet, Set.Subset.rfl, ?_, rfl⟩
  use fun _ => 0
  intro v w h
  exact (h.2 h.1).elim

private lemma edgeSet_finite (A : G.Subgraph) (h : A.verts.Finite) : A.edgeSet.Finite := by
  let : Fintype A.verts := h.fintype
  rw [← A.image_coe_edgeSet_coe]
  exact (Set.toFinite _).image _

private lemma edge_bound (A : G.Subgraph) (h : A.verts.Finite) :
    A.edgeSet.ncard ≤ A.verts.ncard.choose 2 := by
  classical
  let : Fintype A.verts := h.fintype
  rw [← A.image_coe_edgeSet_coe,
    Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)]
  simpa only [Set.ncard_eq_toFinset_card', Set.toFinset_card, ← edgeFinset_card] using
    (card_edgeFinset_le_card_choose_two (G := A.coe))

private lemma all_dists_bdd (G : SimpleGraph V) (n : ℕ) :
    BddAbove (subgraphEdgeDistsToBipartite G n) := by
  refine ⟨n.choose 2, ?_⟩
  rintro _ ⟨A, rfl, hf, rfl⟩
  exact (Nat.sInf_le (all_edges_work A)).trans (edge_bound A hf)

/-- At finite order the supremum bounds every subgraph's distance, and the
infimum giving that distance is witnessed by an actual finite deletion set. -/
lemma deletionBound_of_max_le {f : ℕ → ℕ} (h : ∀ n, maxSubgraphEdgeDistToBipartite G n ≤ f n) :
    DeletionBound G f := by
  intro A hf
  have hmin : minEdgeDistToBipartite A ≤ f A.verts.ncard :=
    (le_csSup (all_dists_bdd G _) (show minEdgeDistToBipartite A ∈ subgraphEdgeDistsToBipartite G _
      from ⟨A, rfl, hf, rfl⟩)).trans (h _)
  have hatt : minEdgeDistToBipartite A ∈ edgeDistancesToBipartite A :=
    Nat.sInf_mem ⟨_, all_edges_work A⟩
  obtain ⟨E, hes, hb, hE⟩ := hatt
  have he := (edgeSet_finite A hf).subset hes
  refine ⟨he.toFinset, ?_, ?_⟩
  · simpa only [Set.ncard_eq_toFinset_card E he, ← hE] using hmin
  · rwa [Set.Finite.coe_toFinset]

end Erdos74.Obstruction

open Erdos74.Obstruction in
theorem Erdos74.erdos_74.disproof : ¬ (type_of% @Erdos74.erdos_74) := by
  intro h
  obtain ⟨V, G, ht, hG⟩ := h witness witness_tendsto
  have hc := four_colorable G (deletionBound_of_max_le hG)
  exact (chromaticNumber_ne_top_iff_exists.mpr ⟨4, hc⟩) ht
