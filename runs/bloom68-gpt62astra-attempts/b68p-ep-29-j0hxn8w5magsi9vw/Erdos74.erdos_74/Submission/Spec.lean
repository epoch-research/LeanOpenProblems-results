import FormalConjecturesUtil
import Submission.FourColor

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

private theorem all_edges_witness {G : SimpleGraph V} (A : G.Subgraph) :
    A.edgeSet.ncard ∈ SimpleGraph.edgeDistancesToBipartite A := by
  refine ⟨A.edgeSet,Set.Subset.rfl,⟨Coloring.mk (fun _ ↦ 0) ?_⟩,rfl⟩
  intro x y xy
  exact (xy.2 xy.1).elim

private theorem edges_sub_finset {G : SimpleGraph V} (A : G.Subgraph) (h : A.verts.Finite) :
    A.edgeSet ⊆ (h.toFinset.sym2 : Set (Sym2 V)) := by
  intro e he
  exact Finset.mem_sym2_iff.mpr fun v hv ↦ h.mem_toFinset.mpr (Subgraph.mem_verts_of_mem_edge he hv)

-- On a fixed number of vertices the possible minima are bounded: deleting all
-- edges costs no more than the cardinality of the symmetric square of the vertices.
private theorem dists_bdd (G : SimpleGraph V) (n : ℕ) : BddAbove (G.subgraphEdgeDistsToBipartite n) := by
  refine ⟨(n+1).choose 2,?_⟩
  rintro m ⟨A,hn,h,rfl⟩
  refine (Nat.sInf_le (all_edges_witness A)).trans ?_
  refine (Set.ncard_le_ncard (edges_sub_finset A h) (Finset.finite_toSet _)).trans ?_
  rw [Set.ncard_coe_finset, Finset.card_sym2, ← Set.ncard_eq_toFinset_card _ h,hn]

-- Apply the bound to the full induced subgraph, attaining the minimum in ℕ.
private theorem local_of_max {G : SimpleGraph V} {f : ℕ → ℕ}
    (hg : ∀ n, G.maxSubgraphEdgeDistToBipartite n ≤ f n) : E74Core.Local G f := by
  classical
  intro s
  let A := (⊤ : G.Subgraph).induce (s : Set V)
  have ha : A.verts.Finite := s.finite_toSet
  have hm : SimpleGraph.minEdgeDistToBipartite A ∈ G.subgraphEdgeDistsToBipartite s.card :=
    ⟨A, Set.ncard_coe_finset _,ha,rfl⟩
  have hle := (le_csSup (dists_bdd G s.card) hm).trans (hg s.card)
  have hmin : SimpleGraph.minEdgeDistToBipartite A ∈ SimpleGraph.edgeDistancesToBipartite A :=
    Nat.sInf_mem ⟨_,all_edges_witness A⟩
  obtain ⟨D,hDA,⟨c⟩,hd⟩ := hmin
  have hD : D.Finite := (Finset.finite_toSet ha.toFinset.sym2).subset (hDA.trans (edges_sub_finset A ha))
  refine ⟨hD.toFinset,?_,fun x ↦ if hx : x ∈ s then c ⟨x,hx⟩ else 0,?_⟩
  · rw [← Set.ncard_eq_toFinset_card _ hD]; omega
  · intro x hx y hy xy hn; dsimp only; rw [dif_pos hx,dif_pos hy]
    exact c.valid (show (A.deleteEdges D).Adj x y from
      ⟨⟨hx,hy,xy⟩,fun h ↦ hn (hD.mem_toFinset.mpr h)⟩)

end Erdos74

theorem Erdos74.erdos_74.disproof : ¬ (type_of% @Erdos74.erdos_74) := by
  intro H
  obtain ⟨V, G, hchi, hg⟩ := H E74Core.slow E74Core.slow_diverges
  have h := (E74Core.four_colorable (Erdos74.local_of_max hg)).chromaticNumber_le
  simp [hchi] at h
