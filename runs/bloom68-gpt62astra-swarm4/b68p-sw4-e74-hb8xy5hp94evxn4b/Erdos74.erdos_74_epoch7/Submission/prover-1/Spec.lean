import FormalConjecturesUtil
import Submission.Branch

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

/-- Deleting all the edges certifies finiteness of the integral minimization problem. -/
private theorem all_edges_mem {G : SimpleGraph V} (A : G.Subgraph) :
    A.edgeSet.ncard ∈ SimpleGraph.edgeDistancesToBipartite A := by
  refine ⟨A.edgeSet, Set.Subset.rfl, ⟨Coloring.mk (fun _ ↦ 0) ?_⟩, rfl⟩
  intro x y h
  exact (h.2 h.1).elim

private theorem verts_sym2_cover {G : SimpleGraph V} (A : G.Subgraph) (hA : A.verts.Finite) :
    A.edgeSet ⊆ (hA.toFinset.sym2 : Set (Sym2 V)) := by
  rintro e
  induction e using Sym2.ind with | h a b =>
  intro he
  exact Finset.mk_mem_sym2_iff.mpr ⟨hA.mem_toFinset.mpr (A.edge_vert he),
    hA.mem_toFinset.mpr (A.edge_vert (Subgraph.mem_edgeSet.mp he).symm)⟩

private theorem subDist_bddAbove (G : SimpleGraph V) (n : ℕ) :
    BddAbove (G.subgraphEdgeDistsToBipartite n) := by
  refine ⟨Nat.choose (n+1) 2, ?_⟩
  rintro m ⟨A, hAn, hAfin, rfl⟩
  calc
    SimpleGraph.minEdgeDistToBipartite A ≤ A.edgeSet.ncard := Nat.sInf_le (all_edges_mem A)
    _ ≤ (hAfin.toFinset.sym2 : Set (Sym2 V)).ncard :=
      Set.ncard_le_ncard (verts_sym2_cover A hAfin) hAfin.toFinset.sym2.finite_toSet
    _ = Nat.choose (n+1) 2 := by
      rw [Set.ncard_coe_finset, Finset.card_sym2, ← Set.ncard_eq_toFinset_card A.verts hAfin, hAn]

/-- Extract an actual finite deletion set and a coloring from the max/min specification. -/
private theorem locallyNear_of_max {G : SimpleGraph V} {f : ℕ → ℕ}
    (h : ∀ n, G.maxSubgraphEdgeDistToBipartite n ≤ f n) :
    ∀ S : Finset V, E74.Fits G (↑S) (f S.card) := by
  classical
  intro S
  let A := (⊤ : G.Subgraph).induce (S : Set V)
  have hA : A.verts = (S : Set V) := rfl
  have hAf : A.verts.Finite := hA ▸ S.finite_toSet
  have hAn : A.verts.ncard = S.card := hA ▸ Set.ncard_coe_finset S
  have hb : SimpleGraph.minEdgeDistToBipartite A ≤ f S.card :=
    (le_csSup (subDist_bddAbove G S.card) ⟨A, hAn, hAf, rfl⟩).trans (h S.card)
  obtain ⟨D, hDA, ⟨c⟩, hD⟩ := Nat.sInf_mem (s := SimpleGraph.edgeDistancesToBipartite A)
    ⟨_, all_edges_mem A⟩
  have hDf : D.Finite := hAf.toFinset.sym2.finite_toSet.subset (hDA.trans (verts_sym2_cover A hAf))
  let q (x : V) : Bool := if hx : x ∈ S then finTwoEquiv (c ⟨x, hx⟩) else false
  refine ⟨hDf.toFinset, ?_, q, ?_⟩
  · rw [← Set.ncard_eq_toFinset_card D hDf, hD]; exact hb
  · intro x y hx hy hxy hsame
    change x ∈ S at hx
    change y ∈ S at hy
    apply hDf.mem_toFinset.mpr
    by_contra hd
    have ha : A.Adj x y := ⟨hx, hy, hxy⟩
    have he := c.valid (show (A.deleteEdges D).coe.Adj ⟨x,hx⟩ ⟨y,hy⟩ from ⟨ha, hd⟩)
    exact he (finTwoEquiv.injective (by simpa [q, hx, hy] using hsame))

/-- Compactness for proper colorings, by the Rado selection principle. -/
private theorem colorable_compact (G : SimpleGraph V) (k : ℕ)
    (h : ∀ S : Finset V, (G.induce (S : Set V)).Colorable k) : G.Colorable k := by
  classical
  let c (S : Finset V) := (h S).some
  obtain ⟨q, hq⟩ := Finset.rado_selection_subtype (β := fun _ : V ↦ Fin k) (fun S x ↦ c S x)
  refine ⟨Coloring.mk q ?_⟩
  intro x y hxy
  obtain ⟨S, hS, hc⟩ := hq {x,y}
  have ex : x ∈ ({x,y} : Finset V) := by simp
  have ey : y ∈ ({x,y} : Finset V) := by simp
  rw [hc ⟨x, ex⟩, hc ⟨y, ey⟩]
  exact (c S).valid hxy

end Erdos74

theorem Erdos74.erdos_74.disproof : ¬ (type_of% @Erdos74.erdos_74) := by
  intro h
  obtain ⟨V, G, htop, hmax⟩ := h E74.slow E74.slow_tendsto
  have hl := Erdos74.locallyNear_of_max hmax
  have hc : G.Colorable 4 := Erdos74.colorable_compact G 4 fun S ↦
    E74.colorable_of_shrink (E74.shrink_of_local _ (E74.local_induce hl (S : Set V)))
  exact (chromaticNumber_ne_top_iff_exists.mpr ⟨4, hc⟩) htop
