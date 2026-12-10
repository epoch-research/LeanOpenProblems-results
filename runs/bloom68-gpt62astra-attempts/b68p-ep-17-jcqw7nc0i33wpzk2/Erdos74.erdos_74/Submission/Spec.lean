import FormalConjecturesUtil
import Submission.BipartiteLayers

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

namespace Erdos74.Counterexample

open Finset _root_.SimpleGraph
variable {V : Type*} {G : SimpleGraph V}

private theorem candidate (A : G.Subgraph) :
    A.edgeSet.ncard ∈ Erdos74.SimpleGraph.edgeDistancesToBipartite A := by
  refine ⟨A.edgeSet,Set.Subset.rfl,⟨Coloring.mk (fun _ ↦ 0) ?_⟩,rfl⟩
  intro v w h
  exact (h.2 h.1).elim

private theorem pairs (A : G.Subgraph) (hA : A.verts.Finite) :
    A.edgeSet ⊆ (hA.toFinset.sym2 : Set (Sym2 V)) := by
  intro e he
  induction e using Sym2.ind with | h v w =>
    exact Finset.mk_mem_sym2_iff.mpr ⟨hA.mem_toFinset.mpr (A.edge_vert he),
      hA.mem_toFinset.mpr (A.edge_vert (A.adj_symm he))⟩

private theorem above (G : SimpleGraph V) (n : ℕ) :
    BddAbove (Erdos74.SimpleGraph.subgraphEdgeDistsToBipartite G n) := by
  refine ⟨(n+1)^2,?_⟩
  rintro m ⟨A,hn,hA,rfl⟩
  apply (Nat.sInf_le (candidate A)).trans
  apply (Set.ncard_le_ncard (pairs A hA) (Finset.finite_toSet _)).trans
  rw [Set.ncard_coe_finset,Finset.card_sym2, ← Set.ncard_eq_toFinset_card _ hA,hn]
  exact Nat.choose_le_pow ..

/-- Extract a finite edge set repairing the graph on `P` from the extremal
bound. The deletion minimum is attained, and the set whose supremum defines
the maximum is bounded because a finite subgraph has only finitely many pairs. -/
theorem spec_local {f : ℕ → ℕ} (h : ∀ n, Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite G n ≤ f n)
    (P : Finset V) : ∃ D : Finset (Sym2 V), D.card ≤ f P.card ∧ Bip (G.deleteEdges ↑D) ↑P := by
  classical
  let A := (⊤ : G.Subgraph).induce ↑P
  have hf : A.verts.Finite := P.finite_toSet
  have hn : A.verts.ncard = P.card := Set.ncard_coe_finset _
  have hmin : Erdos74.SimpleGraph.minEdgeDistToBipartite A ≤ f P.card :=
    (le_csSup (above G _) (show _ ∈ Erdos74.SimpleGraph.subgraphEdgeDistsToBipartite G P.card from
      ⟨A,hn,hf,rfl⟩)).trans (h _)
  obtain ⟨E,heA,hB,hE⟩ := Nat.sInf_mem (show (Erdos74.SimpleGraph.edgeDistancesToBipartite A).Nonempty from
      ⟨_,candidate A⟩)
  have hefin : E.Finite := (Finset.finite_toSet _).subset (heA.trans (pairs A hf))
  refine ⟨hefin.toFinset, ?_,?_⟩
  · rw [← Set.ncard_eq_toFinset_card E hefin,hE]; exact hmin
  · obtain ⟨c⟩ := hB
    refine ⟨fun x ↦ if hx : x ∈ P then c ⟨x,hx⟩ else 0, ?_⟩
    intro x hx y hy hxy
    simp only [dif_pos (show x ∈ P from hx),dif_pos (show y ∈ P from hy)]
    exact c.valid ⟨⟨hx,hy,(deleteEdges_adj.mp hxy).1⟩, fun he ↦
      (deleteEdges_adj.mp hxy).2 (hefin.mem_toFinset.mpr he)⟩

end Erdos74.Counterexample

theorem Erdos74.erdos_74.disproof : ¬ (type_of% @Erdos74.erdos_74) := by
  intro h
  obtain ⟨V,G,ht,hG⟩ := h Erdos74.Counterexample.slow Erdos74.Counterexample.tends_slow
  have hc := (Erdos74.Counterexample.four_global G (Erdos74.Counterexample.spec_local hG)).chromaticNumber_le
  simp [ht] at hc
