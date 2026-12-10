import FormalConjecturesUtil
import Submission.Bounds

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

namespace E74Spec

open SimpleGraph Erdos74.SimpleGraph

universe u
variable {V : Type u} {G : SimpleGraph V}

lemma edgeSet_finite (A : G.Subgraph) (hA : A.verts.Finite) : A.edgeSet.Finite := by
  let := hA.fintype
  rw [← A.image_coe_edgeSet_coe]
  exact (Set.toFinite A.coe.edgeSet).image _

lemma delete_all_bipartite (A : G.Subgraph) :
    (A.deleteEdges A.edgeSet).coe.IsBipartite := by
  refine ⟨Coloring.mk (fun _ => 0) ?_⟩
  intro v w h
  exact (h.2 h.1).elim

lemma min_mem (A : G.Subgraph) :
    minEdgeDistToBipartite A ∈ edgeDistancesToBipartite A :=
  Nat.sInf_mem ⟨A.edgeSet.ncard, A.edgeSet, Set.Subset.rfl, delete_all_bipartite A, rfl⟩

lemma min_le_choose (A : G.Subgraph) (hA : A.verts.Finite) :
    minEdgeDistToBipartite A ≤ A.verts.ncard.choose 2 := by
  classical
  let := hA.fintype
  have hm : minEdgeDistToBipartite A ≤ A.edgeSet.ncard :=
    Nat.sInf_le ⟨A.edgeSet, Set.Subset.rfl, delete_all_bipartite A, rfl⟩
  have hi : A.edgeSet.ncard ≤ A.coe.edgeSet.ncard := by
    rw [← A.image_coe_edgeSet_coe]
    exact Set.ncard_image_le (Set.toFinite _)
  exact hm.trans (hi.trans (by
    simpa only [edgeFinset_card, Set.fintypeCard_eq_ncard] using
      (card_edgeFinset_le_card_choose_two (G := A.coe))))

lemma distances_bdd (G : SimpleGraph V) (n : ℕ) :
    BddAbove (subgraphEdgeDistsToBipartite G n) := by
  refine ⟨n.choose 2, ?_⟩
  rintro x ⟨A, hcard, hfin, rfl⟩
  simpa [hcard] using min_le_choose A hfin

/-- The numerical budget in the problem bounds the auxiliary ordered cut cost. -/
lemma directed_budget_of_max (G : SimpleGraph V) (f : ℕ → ℕ)
    (h : ∀ n, maxSubgraphEdgeDistToBipartite G n ≤ f n) (S : Finset V) :
    E74.beta (G.induce (S : Set V)) ≤ 2 * f S.card := by
  let A : G.Subgraph := (⊤ : G.Subgraph).induce (S : Set V)
  have hA : A.verts.Finite := S.finite_toSet
  have hcard : A.verts.ncard = S.card := Set.ncard_coe_finset S
  have hm : minEdgeDistToBipartite A ≤ f A.verts.ncard :=
    (le_csSup (distances_bdd G _) ⟨A, rfl, hA, rfl⟩).trans (h _)
  obtain ⟨E, hE, hb, hc⟩ := min_mem A
  have hEf : E.Finite := (edgeSet_finite A hA).subset hE
  have hcount : E.ncard ≤ f S.card := by simpa only [hc, hcard] using hm
  exact (E74.beta_le_twice_induced_deletion S E hEf hb).trans
    (Nat.mul_le_mul_left 2 hcount)

end E74Spec

theorem Erdos74.erdos_74.disproof : ¬ (type_of% @Erdos74.erdos_74) := by
  intro h
  obtain ⟨f, hf, hforces⟩ := E74.divergent_budget
  obtain ⟨V, G, htop, hbudget⟩ := h f hf
  have hcolor : G.Colorable 3 := hforces G
    (fun S => E74Spec.directed_budget_of_max G f hbudget S)
  exact (SimpleGraph.chromaticNumber_ne_top_iff_exists.mpr ⟨3, hcolor⟩) htop
