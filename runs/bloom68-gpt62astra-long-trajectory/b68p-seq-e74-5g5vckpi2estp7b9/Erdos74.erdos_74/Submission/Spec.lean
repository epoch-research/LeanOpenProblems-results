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

namespace Erdos74Obstruction

variable {V : Type*} {G : SimpleGraph V}

-- A uniform bound for the supremum over subgraphs of the same order.
private theorem edgeBound (A : G.Subgraph) (hfin : A.verts.Finite) :
    A.edgeSet.Finite ∧ A.edgeSet.ncard ≤ (A.verts.ncard + 1).choose 2 := by
  classical
  let s := hfin.toFinset
  have hs : A.edgeSet ⊆ (s.sym2 : Set _) := by
    intro e he
    rw [Finset.mem_coe, Finset.mem_sym2_iff]
    intro v hv
    exact hfin.mem_toFinset.mpr (A.mem_verts_of_mem_edge he hv)
  refine ⟨s.sym2.finite_toSet.subset hs, ?_⟩
  simpa only [Set.ncard_coe_finset, Finset.card_sym2, s, ← Set.ncard_eq_toFinset_card] using
    Set.ncard_le_ncard hs s.sym2.finite_toSet

private theorem allEdges (A : G.Subgraph) :
    A.edgeSet.ncard ∈ Erdos74.SimpleGraph.edgeDistancesToBipartite A := by
  refine ⟨A.edgeSet, Set.Subset.rfl, ?_, rfl⟩
  refine ⟨SimpleGraph.Coloring.mk (fun _ => 0) (fun {x y} h => ?_)⟩
  exact (h.2 h.1).elim

/-- Extract a cut attaining the minimum for the graph induced by a finite vertex set. -/
private theorem localOfSpec {f : ℕ → ℕ}
    (h : ∀ n, Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite G n ≤ f n) :
    LocalCut G f := by
  classical
  intro s
  let A := (⊤ : G.Subgraph).induce (s : Set V)
  have hv : A.verts.ncard = s.card := by simp [A]
  have ha : Erdos74.SimpleGraph.minEdgeDistToBipartite A ∈
      Erdos74.SimpleGraph.subgraphEdgeDistsToBipartite G s.card := ⟨A, hv, s.finite_toSet, rfl⟩
  have hbdd : BddAbove (Erdos74.SimpleGraph.subgraphEdgeDistsToBipartite G s.card) := by
    refine ⟨(s.card + 1).choose 2, ?_⟩
    rintro _ ⟨B, hB, hBfin, rfl⟩
    have hle := (edgeBound B hBfin).2
    rw [hB] at hle
    exact (Nat.sInf_le (allEdges B)).trans hle
  have hmin := (le_csSup hbdd ha).trans (h s.card)
  obtain ⟨D, hD, hbip, heq⟩ := Nat.sInf_mem (s := Erdos74.SimpleGraph.edgeDistancesToBipartite A)
    ⟨_, allEdges A⟩
  have hDfin : D.Finite := (edgeBound A s.finite_toSet).1.subset hD
  obtain ⟨c⟩ := hbip
  let col (x : V) := if hx : x ∈ s then c ⟨x, hx⟩ else 0
  refine ⟨hDfin.toFinset, ?_, col, ?_⟩
  · rw [← Set.ncard_eq_toFinset_card D hDfin, heq]
    exact hmin
  · intro x hx y hy hxy hnot
    have hadj : (A.deleteEdges D).coe.Adj ⟨x, hx⟩ ⟨y, hy⟩ :=
      ⟨⟨hx, hy, hxy⟩, fun hmem => hnot (hDfin.mem_toFinset.mpr hmem)⟩
    simpa [col, hx, hy] using c.valid hadj

end Erdos74Obstruction

open Erdos74Obstruction in
theorem Erdos74.erdos_74.disproof : ¬ (type_of% @Erdos74.erdos_74) := by
  intro h
  obtain ⟨V, G, hχ, hcut⟩ := h slowBudget tendsto_slowBudget
  have hle := (fourColorable G (localOfSpec hcut)).chromaticNumber_le
  simp [hχ] at hle
