import FormalConjecturesUtil
import Submission.Scales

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

/-
We disprove the conjecture with the function `slow` of `Submission.Scales`.
At successively larger sizes we can delete a common set of edges to obtain
local bipartiteness (`Submission.Local`). On a finite vertex set, start with
an exact bicoloring at the largest size and restore the edges in reverse order,
maintaining an approximate bicoloring (`Submission.Approx`). The final labels
give three colors. `Submission.Scales` passes to the whole graph by compactness.

Here we relate the extrema in the question to the required bounds on finite sets.
-/

private theorem finite_edges_bound {G : SimpleGraph V} (A : G.Subgraph) (h : A.verts.Finite) :
    A.edgeSet.Finite ∧ A.edgeSet.ncard ≤ A.verts.ncard * A.verts.ncard := by
  let f : V × V → Sym2 V := fun p => s(p.1, p.2)
  have hs : A.edgeSet ⊆ f '' (A.verts ×ˢ A.verts) := by
    intro e
    refine Sym2.ind ?_ e
    intro x y he
    have hxy : A.Adj x y := he
    exact ⟨(x, y), ⟨A.edge_vert hxy, A.edge_vert hxy.symm⟩, rfl⟩
  have hf := (h.prod h).image f
  refine ⟨hf.subset hs, ?_⟩
  calc
    _ ≤ (f '' (A.verts ×ˢ A.verts)).ncard := Set.ncard_le_ncard hs hf
    _ ≤ (A.verts ×ˢ A.verts).ncard := Set.ncard_image_le (h.prod h)
    _ = _ := Set.ncard_prod

private theorem delete_all_mem {G : SimpleGraph V} (A : G.Subgraph) :
    A.edgeSet.ncard ∈ SimpleGraph.edgeDistancesToBipartite A := by
  refine ⟨A.edgeSet, Set.Subset.rfl, ?_, rfl⟩
  refine ⟨Coloring.mk (fun _ => (0 : Fin 2)) ?_⟩
  intro x y hxy
  have h : A.Adj x y ∧ s(x.val, y.val) ∉ A.edgeSet := hxy
  exact (h.2 h.1).elim

private theorem distances_bounded (G : SimpleGraph V) (n : ℕ) :
    BddAbove (G.subgraphEdgeDistsToBipartite n) := by
  refine ⟨n * n, ?_⟩
  rintro _ ⟨A, hA, hfin, rfl⟩
  refine (Nat.sInf_le (delete_all_mem A)).trans ?_
  simpa only [hA] using (finite_edges_bound A hfin).2

/-- For this particular diverging bound even three colors suffice. -/
theorem colorable_of_distance_bound {G : SimpleGraph V}
    (h : ∀ n, G.maxSubgraphEdgeDistToBipartite n ≤ slow n) : G.Colorable 3 := by
  classical
  apply three_colorable_of_slow
  intro S
  let A := (⊤ : G.Subgraph).induce (S : Set V)
  have hfin : A.verts.Finite := S.finite_toSet
  have hnum : A.verts.ncard = S.card := Set.ncard_coe_finset S
  have hmin : SimpleGraph.minEdgeDistToBipartite A ≤ slow S.card := by
    refine le_trans ?_ (h S.card)
    exact le_csSup (distances_bounded G S.card) ⟨A, hnum, hfin, rfl⟩
  have hreal : SimpleGraph.minEdgeDistToBipartite A ∈ SimpleGraph.edgeDistancesToBipartite A :=
    Nat.sInf_mem ⟨_, delete_all_mem A⟩
  obtain ⟨E, he, hb, hcard⟩ := hreal
  have hef := (finite_edges_bound A hfin).1.subset he
  refine ⟨hef.toFinset, ?_, ?_⟩
  · rw [← Set.ncard_eq_toFinset_card E hef, hcard]
    exact hmin
  rw [hef.coe_toFinset]
  obtain ⟨c⟩ := hb
  let d (x : V) : Fin 2 := if hx : x ∈ S then c ⟨x, hx⟩ else 0
  refine ⟨d, ?_⟩
  intro x y hx hy hxy
  simp only [d, dif_pos hx, dif_pos hy]
  obtain ⟨hadj, hkeep⟩ := deleteEdges_adj.mp hxy
  apply c.valid
  exact ⟨⟨hx, hy, hadj⟩, hkeep⟩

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
  obtain ⟨V, G, hχ, hb⟩ := h Erdos74.slow Erdos74.tendsto_slow
  have hc : G.Colorable 3 := Erdos74.colorable_of_distance_bound hb
  exact chromaticNumber_ne_top_iff_exists.mpr ⟨3, hc⟩ hχ
