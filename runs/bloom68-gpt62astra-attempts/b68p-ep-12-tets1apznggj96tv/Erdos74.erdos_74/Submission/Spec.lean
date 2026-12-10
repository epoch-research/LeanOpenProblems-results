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

private lemma delete_all_mem {G : SimpleGraph V} (A : G.Subgraph) :
    A.edgeSet.ncard ∈ SimpleGraph.edgeDistancesToBipartite A :=
  ⟨A.edgeSet, Set.Subset.rfl, ⟨Coloring.mk (fun _ => (0 : Fin 2))
    (fun {_ _} huv => (huv.2 huv.1).elim)⟩, rfl⟩

private lemma edgeSet_subset_pairs {G : SimpleGraph V} (A : G.Subgraph) {T : Finset V}
    (hT : A.verts ⊆ (T : Set V)) : A.edgeSet ⊆ (T.sym2 : Set (Sym2 V)) :=
  fun _ he => Finset.mem_sym2_iff.mpr fun _ hv => hT (Subgraph.mem_verts_of_mem_edge he hv)

private lemma dists_bddAbove (G : SimpleGraph V) (n : ℕ) :
    BddAbove (G.subgraphEdgeDistsToBipartite n) := by
  refine ⟨(n + 1).choose 2, ?_⟩
  rintro _ ⟨A, rfl, hf, rfl⟩
  refine (Nat.sInf_le (delete_all_mem A)).trans ?_
  have hsub := edgeSet_subset_pairs A (T := hf.toFinset) (by simp)
  simpa only [Set.ncard_coe_finset, Finset.card_sym2, ← Set.ncard_eq_toFinset_card _ hf]
    using Set.ncard_le_ncard hsub hf.toFinset.sym2.finite_toSet

lemma localDelete_of_budget {G : SimpleGraph V} {b k : ℕ}
    (h : ∀ n ≤ b, G.maxSubgraphEdgeDistToBipartite n ≤ k) : Erdos74Aux.LocalDelete G b k := by
  classical
  intro S hS
  let A := (⊤ : G.Subgraph).induce (S : Set V)
  have hmem : SimpleGraph.minEdgeDistToBipartite A ∈ G.subgraphEdgeDistsToBipartite S.card :=
    ⟨A, Set.ncard_coe_finset S, S.finite_toSet, rfl⟩
  have hmin := (le_csSup (dists_bddAbove G S.card) hmem).trans (h _ hS)
  obtain ⟨E, hE, ⟨c⟩, heq⟩ := Nat.sInf_mem (s := SimpleGraph.edgeDistancesToBipartite A)
    ⟨_, delete_all_mem A⟩
  have hf : E.Finite := S.sym2.finite_toSet.subset (hE.trans (edgeSet_subset_pairs A Set.Subset.rfl))
  refine ⟨hf.toFinset, ?_, fun v => if hv : v ∈ S then c ⟨v, hv⟩ else 0, ?_⟩
  · rw [← Set.ncard_eq_toFinset_card _ hf]
    exact heq.le.trans hmin
  · intro x y hx hy hxy
    rw [Set.Finite.coe_toFinset, SimpleGraph.deleteEdges_adj] at hxy
    simp only [dif_pos hx, dif_pos hy]
    exact c.valid ⟨⟨hx, hy, hxy.1⟩, hxy.2⟩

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
  obtain ⟨f, hf, hc⟩ := Erdos74Aux.slow_budget
  obtain ⟨V, G, htop, hbound⟩ := h f hf
  have hfour : G.Colorable 4 := hc V G fun _ _ hfk =>
    Erdos74.localDelete_of_budget fun n hn => (hbound n).trans (hfk n hn)
  exact (chromaticNumber_ne_top_iff_exists.mpr ⟨4, hfour⟩) htop
