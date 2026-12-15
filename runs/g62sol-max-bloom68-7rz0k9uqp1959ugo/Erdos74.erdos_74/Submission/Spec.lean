import FormalConjecturesUtil
import Submission.SlowColoring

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

private theorem deleteAll (G : SimpleGraph V) (A : G.Subgraph) :
    A.edgeSet.ncard ∈ SimpleGraph.edgeDistancesToBipartite A := by
  refine ⟨A.edgeSet, Set.Subset.rfl, ⟨Coloring.mk (fun _ ↦ (0 : Fin 2)) ?_⟩, rfl⟩
  intro x y hadj
  change (A.deleteEdges A.edgeSet).Adj x.val y.val at hadj
  obtain ⟨h, hn⟩ := A.deleteEdges_adj A.edgeSet x.val y.val |>.mp hadj
  exact (hn (Subgraph.mem_edgeSet.mpr h)).elim

private theorem allEdgesIn (G : SimpleGraph V) (A : G.Subgraph) (hA : A.verts.Finite) :
    A.edgeSet ⊆ (hA.toFinset.sym2 : Set (Sym2 V)) := by
  classical
  intro e he
  exact Finset.mem_sym2_iff.mpr fun x hx ↦ by simpa using Subgraph.mem_verts_of_mem_edge he hx

private theorem distBounded (G : SimpleGraph V) (n : ℕ) :
    BddAbove (SimpleGraph.subgraphEdgeDistsToBipartite G n) := by
  classical
  refine ⟨(n + 1).choose 2, ?_⟩
  rintro z ⟨A, hn, hA, rfl⟩
  calc
    _ ≤ A.edgeSet.ncard := Nat.sInf_le (deleteAll G A)
    _ ≤ ((hA.toFinset.sym2 : Finset (Sym2 V)) : Set (Sym2 V)).ncard :=
      Set.ncard_le_ncard (allEdgesIn G A hA) (hA.toFinset.sym2.finite_toSet)
    _ = _ := by rw [Set.ncard_coe_finset, Finset.card_sym2, ← Set.ncard_eq_toFinset_card _ hA, hn]

/-- The supremum bound in the specification implies the finite local property. -/
private theorem fromSpecification (G : SimpleGraph V)
    (hG : ∀ n, G.maxSubgraphEdgeDistToBipartite n ≤ SlowColoring.slow n) :
    SlowColoring.Local SlowColoring.slow G := by
  classical
  intro W
  let A := (⊤ : G.Subgraph).induce (W : Set V)
  have hA : A.verts.Finite := W.finite_toSet
  have hAcard : A.verts.ncard = W.card := Set.ncard_coe_finset W
  have hAmem : SimpleGraph.minEdgeDistToBipartite A ∈
      SimpleGraph.subgraphEdgeDistsToBipartite G W.card := ⟨A, hAcard, hA, rfl⟩
  have hMin : SimpleGraph.minEdgeDistToBipartite A ≤ SlowColoring.slow W.card :=
    (le_csSup (distBounded G W.card) hAmem).trans (hG W.card)
  obtain ⟨E, hE, ⟨c⟩, hEcard⟩ := Nat.sInf_mem ⟨_, deleteAll G A⟩
  have hEf : E.Finite := (hA.toFinset.sym2.finite_toSet).subset (hE.trans (allEdgesIn G A hA))
  let F := hEf.toFinset
  have hF : (F : Set (Sym2 V)) = E := hEf.coe_toFinset
  have hNum : F.card = E.ncard := by rw [← hF, Set.ncard_coe_finset]
  let C (x : V) : ZMod 2 := if hx : x ∈ (W : Set V) then ZMod.finEquiv 2 (c ⟨x,hx⟩) else 0
  refine ⟨F, (hNum.trans hEcard).le.trans hMin, ?_, C, ?_⟩
  · intro e he x hx
    have he' : e ∈ E := hF ▸ he
    exact Subgraph.mem_verts_of_mem_edge (hE he') hx
  · intro x y hx hy hxy
    have hxy' := deleteEdges_adj.mp hxy
    have hh : (A.deleteEdges E).coe.Adj ⟨x,hx⟩ ⟨y,hy⟩ :=
      ⟨⟨hx, hy, hxy'.1⟩, by
        change s(x, y) ∉ E
        rw [← hF]
        exact hxy'.2⟩
    simpa only [C, dif_pos hx, dif_pos hy] using (ZMod.finEquiv 2).injective.ne (c.valid hh)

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
  obtain ⟨V, G, htop, hlocal⟩ := h SlowColoring.slow SlowColoring.slow_tendsto
  have hchi := chromaticNumber_le_iff_colorable.mpr
    (SlowColoring.local_colorable G (fromSpecification G hlocal))
  rw [htop] at hchi
  simp at hchi
