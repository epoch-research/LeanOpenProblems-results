import FormalConjecturesUtil
import Submission.Basic
import Submission.Conclusion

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

/-- Every edge of a subgraph is represented by a pair of its vertices. -/
private theorem edgeSet_subset_vertexPairs {G : SimpleGraph V} (A : G.Subgraph) :
    A.edgeSet ⊆ (fun p : V × V => s(p.1, p.2)) '' (A.verts ×ˢ A.verts) := by
  intro e he
  induction e using Sym2.ind with
  | h v w =>
    exact ⟨(v, w), ⟨A.edge_vert he, A.edge_vert (A.adj_symm he)⟩, rfl⟩

/-- Finitely many vertices give finitely many edges, even in an infinite ambient graph. -/
theorem finite_edgeSet_of_finite_verts {G : SimpleGraph V} (A : G.Subgraph)
    (hA : A.verts.Finite) : A.edgeSet.Finite :=
  ((hA.prod hA).image (fun p : V × V => s(p.1, p.2))).subset
    (edgeSet_subset_vertexPairs A)

/-- A coarse uniform edge bound in terms of the number of vertices. -/
theorem edgeSet_ncard_le_sq {G : SimpleGraph V} (A : G.Subgraph)
    (hA : A.verts.Finite) : A.edgeSet.ncard ≤ A.verts.ncard ^ 2 := by
  calc
    A.edgeSet.ncard ≤
        ((fun p : V × V => s(p.1, p.2)) '' (A.verts ×ˢ A.verts)).ncard :=
      Set.ncard_le_ncard (edgeSet_subset_vertexPairs A)
        ((hA.prod hA).image (fun p : V × V => s(p.1, p.2)))
    _ ≤ (A.verts ×ˢ A.verts).ncard := Set.ncard_image_le (hA.prod hA)
    _ = A.verts.ncard ^ 2 := by rw [Set.ncard_prod, pow_two]

/-- Deleting all edges is always feasible. -/
theorem edgeSet_ncard_mem_edgeDistancesToBipartite {G : SimpleGraph V}
    (A : G.Subgraph) : A.edgeSet.ncard ∈ SimpleGraph.edgeDistancesToBipartite A := by
  refine ⟨A.edgeSet, subset_rfl, ?_, rfl⟩
  refine ⟨SimpleGraph.Coloring.mk (fun _ => (0 : Fin 2)) ?_⟩
  intro v w hvw
  exact (hvw.2 hvw.1).elim

set_option backward.isDefEq.respectTransparency false in
/-- On a finite vertex set, the infimum is attained by a finite deletion set. -/
theorem exists_finset_minEdgeDistToBipartite {G : SimpleGraph V}
    (A : G.Subgraph) (hA : A.verts.Finite) :
    ∃ D : Finset (Sym2 V), (D : Set (Sym2 V)) ⊆ A.edgeSet ∧
      D.card = SimpleGraph.minEdgeDistToBipartite A ∧
      IsBipartite (A.deleteEdges (D : Set (Sym2 V))).coe := by
  classical
  have hm : SimpleGraph.minEdgeDistToBipartite A ∈
      SimpleGraph.edgeDistancesToBipartite A :=
    Nat.sInf_mem ⟨A.edgeSet.ncard, edgeSet_ncard_mem_edgeDistancesToBipartite A⟩
  rcases hm with ⟨E, hEA, hEcol, hEcard⟩
  have hEfin : E.Finite := (finite_edgeSet_of_finite_verts A hA).subset hEA
  refine ⟨hEfin.toFinset, ?_, ?_, ?_⟩
  · simpa only [hEfin.coe_toFinset] using hEA
  · simpa only [Set.ncard_eq_toFinset_card E hEfin] using hEcard
  · rw [hEfin.coe_toFinset]
    exact hEcol

/-- The domain of the profile supremum is bounded without any ambient finiteness assumption. -/
theorem bddAbove_subgraphEdgeDistsToBipartite (G : SimpleGraph V) (n : ℕ) :
    BddAbove (G.subgraphEdgeDistsToBipartite n) := by
  refine ⟨n ^ 2, ?_⟩
  rintro k ⟨A, hcard, hfinite, rfl⟩
  calc
    SimpleGraph.minEdgeDistToBipartite A ≤ A.edgeSet.ncard :=
      csInf_le' (edgeSet_ncard_mem_edgeDistancesToBipartite A)
    _ ≤ A.verts.ncard ^ 2 := edgeSet_ncard_le_sq A hfinite
    _ = n ^ 2 := by rw [hcard]

set_option backward.isDefEq.respectTransparency false in
/-- Deleting ambient edges after inducing the top subgraph gives the expected induced graph. -/
theorem coe_induce_top_deleteEdges (G : SimpleGraph V) (S : Set V)
    (E : Set (Sym2 V)) :
    (((⊤ : G.Subgraph).induce S).deleteEdges E).coe = (G.deleteEdges E).induce S := by
  ext v w
  simp [SimpleGraph.Subgraph.coe_adj, SimpleGraph.Subgraph.deleteEdges_adj,
    SimpleGraph.Subgraph.induce_adj]

set_option backward.isDefEq.respectTransparency false in
/-- A bound on the given edge-deletion profile supplies the finite repairability API. -/
theorem repairable_of_max_bound (G : SimpleGraph V) (f : ℕ → ℕ)
    (h : ∀ n, G.maxSubgraphEdgeDistToBipartite n ≤ f n) (S : Finset V) :
    Erdos74Proof.Repairable G S (f S.card) := by
  classical
  let A : G.Subgraph := (⊤ : G.Subgraph).induce (S : Set V)
  have hA : A.verts.Finite := S.finite_toSet
  obtain ⟨D, _, hDcard, hDcol⟩ := exists_finset_minEdgeDistToBipartite A hA
  refine ⟨D, ?_, ?_⟩
  · calc
      D.card = SimpleGraph.minEdgeDistToBipartite A := hDcard
      _ ≤ G.maxSubgraphEdgeDistToBipartite S.card := by
        apply le_csSup (bddAbove_subgraphEdgeDistsToBipartite G S.card)
        exact ⟨A, Set.ncard_coe_finset S, hA, rfl⟩
      _ ≤ f S.card := h S.card
  · simpa only [A, coe_induce_top_deleteEdges] using hDcol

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
  obtain ⟨V, G, htop, hbound⟩ :=
    h Erdos74Proof.slowBudget Erdos74Proof.slowBudget_tendsto
  have hc : G.Colorable 4 := Erdos74Proof.colorable_of_slowBudget G
    (Erdos74.repairable_of_max_bound G Erdos74Proof.slowBudget hbound)
  have hle : G.chromaticNumber ≤ (4 : ℕ∞) := hc.chromaticNumber_le
  rw [htop] at hle
  exact (not_le_of_gt (ENat.natCast_lt_top 4)) hle
