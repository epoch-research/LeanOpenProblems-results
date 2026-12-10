import FormalConjecturesUtil
import Submission.Bands
import Submission.CompactWalk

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

/-- Finite vertex sets give a uniform bound for the size of the edge sets here,
so that the supremum in the definition is a bounded supremum of naturals. -/
private lemma edgeSet_bound {G : SimpleGraph V} (A : G.Subgraph) (hA : A.verts.Finite) :
    A.edgeSet.Finite ∧ A.edgeSet.ncard ≤ A.verts.ncard * A.verts.ncard := by
  let p : V × V → Sym2 V := fun z => s(z.1, z.2)
  have hs : A.edgeSet ⊆ p '' (A.verts ×ˢ A.verts) := by
    intro e
    induction e using Sym2.ind with
    | h u v =>
      intro he
      have huv := Subgraph.mem_edgeSet.mp he
      exact ⟨(u, v), ⟨huv.fst_mem, huv.snd_mem⟩, rfl⟩
  have hp := (hA.prod hA).image p
  refine ⟨hp.subset hs, ?_⟩
  calc A.edgeSet.ncard ≤ (p '' (A.verts ×ˢ A.verts)).ncard := Set.ncard_le_ncard hs hp
    _ ≤ (A.verts ×ˢ A.verts).ncard := Set.ncard_image_le (hA.prod hA)
    _ = _ := Set.ncard_prod

private lemma deleteAll_mem {G : SimpleGraph V} (A : G.Subgraph) :
    A.edgeSet.ncard ∈ SimpleGraph.edgeDistancesToBipartite A := by
  refine ⟨A.edgeSet, Set.Subset.rfl, ⟨Coloring.mk (fun _ => (0 : Fin 2)) ?_⟩, rfl⟩
  intro u v huv
  exact (huv.2 huv.1).elim

/-- Unpack the extremal quantities in the question into local edge-deletion certificates. -/
private lemma local_deletions_of_bound (G : SimpleGraph V) (f : ℕ → ℕ)
    (hG : ∀ n, G.maxSubgraphEdgeDistToBipartite n ≤ f n) (s : Finset V) :
    ∃ E : Finset (Sym2 V), E.card ≤ f s.card ∧
      ((G.deleteEdges (↑E : Set _)).induce (↑s : Set V)).IsBipartite := by
  classical
  let A : G.Subgraph := (⊤ : G.Subgraph).induce (↑s : Set V)
  have hAv : A.verts.ncard = s.card := Set.ncard_coe_finset _
  have hAf : A.verts.Finite := s.finite_toSet
  have hbd : BddAbove (G.subgraphEdgeDistsToBipartite s.card) := by
    refine ⟨s.card * s.card, ?_⟩
    rintro _ ⟨B, hN, hfin, rfl⟩
    calc SimpleGraph.minEdgeDistToBipartite B ≤ B.edgeSet.ncard := Nat.sInf_le (deleteAll_mem B)
      _ ≤ B.verts.ncard * B.verts.ncard := (edgeSet_bound B hfin).2
      _ = _ := by rw [hN]
  have hmin : SimpleGraph.minEdgeDistToBipartite A ≤ G.maxSubgraphEdgeDistToBipartite s.card :=
    le_csSup hbd ⟨A, hAv, hAf, rfl⟩
  obtain ⟨E, hE, hB, hcard⟩ := Nat.sInf_mem (s := SimpleGraph.edgeDistancesToBipartite A)
    ⟨_, deleteAll_mem A⟩
  have hEf := (edgeSet_bound A hAf).1.subset hE
  refine ⟨hEf.toFinset, ?_, ?_⟩
  · rw [← Set.ncard_eq_toFinset_card E hEf, hcard]
    exact hmin.trans (hG _)
  · rw [hEf.coe_toFinset]
    refine hB.mono_left ?_
    intro u v huv
    have ha := SimpleGraph.deleteEdges_adj.mp (SimpleGraph.induce_adj.mp huv)
    exact ⟨⟨u.property, v.property, ha.1⟩, ha.2⟩

end Erdos74

theorem Erdos74.erdos_74.disproof : ¬ (type_of% @Erdos74.erdos_74) := by
  intro h
  obtain ⟨f, hf, barriers⟩ := Erdos74.short_barriers Erdos74.radii
  obtain ⟨V, G, hχ, hdist⟩ := h f hf
  have hc := Erdos74.colorable_of_barriers G
    (barriers G (Erdos74.local_deletions_of_bound G f hdist))
  exact (chromaticNumber_ne_top_iff_exists.mpr ⟨_, hc⟩) hχ
