import FormalConjecturesUtil
import Submission.Profile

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

variable {G : SimpleGraph V} (A : G.Subgraph)

lemma edgeSet_subset_pairs : A.edgeSet ⊆
    (fun p : V × V => s(p.1, p.2)) '' (A.verts ×ˢ A.verts) := by
  intro e he
  induction e using Sym2.ind with
  | h v w =>
    exact ⟨(v,w), ⟨A.edge_vert he, A.edge_vert (A.adj_symm he)⟩, rfl⟩

lemma finite_edgeSet (hA : A.verts.Finite) : A.edgeSet.Finite :=
  ((hA.prod hA).image _).subset (edgeSet_subset_pairs A)

lemma ncard_edgeSet_le_sq (hA : A.verts.Finite) : A.edgeSet.ncard ≤ A.verts.ncard ^ 2 := by
  calc
    A.edgeSet.ncard ≤ ((fun p : V × V => s(p.1, p.2)) ''
        (A.verts ×ˢ A.verts)).ncard :=
      Set.ncard_le_ncard (edgeSet_subset_pairs A) ((hA.prod hA).image _)
    _ ≤ (A.verts ×ˢ A.verts).ncard := Set.ncard_image_le (hA.prod hA)
    _ = A.verts.ncard ^ 2 := by rw [Set.ncard_prod, pow_two]

lemma delete_all_bipartite : (A.deleteEdges A.edgeSet).coe.IsBipartite := by
  refine ⟨_root_.SimpleGraph.Coloring.mk (fun _ => (0 : Fin 2)) ?_⟩
  intro v w h
  exact False.elim (h.2 h.1)

lemma all_edges_mem : A.edgeSet.ncard ∈ SimpleGraph.edgeDistancesToBipartite A :=
  ⟨A.edgeSet, Set.Subset.rfl, delete_all_bipartite A, rfl⟩

lemma edgeDistances_nonempty : (SimpleGraph.edgeDistancesToBipartite A).Nonempty :=
  ⟨_, all_edges_mem A⟩

lemma minDist_le_edges : SimpleGraph.minEdgeDistToBipartite A ≤ A.edgeSet.ncard :=
  Nat.sInf_le (all_edges_mem A)

lemma exists_minimizer : ∃ E : Set (Sym2 V), E ⊆ A.edgeSet ∧
    (A.deleteEdges E).coe.IsBipartite ∧ E.ncard = SimpleGraph.minEdgeDistToBipartite A :=
  by
    obtain ⟨E, hE, hb, heq⟩ := Nat.sInf_mem (edgeDistances_nonempty A)
    exact ⟨E, hE, hb, heq⟩

lemma subgraphDists_bddAbove (G : SimpleGraph V) (n : ℕ) :
    BddAbove (SimpleGraph.subgraphEdgeDistsToBipartite G n) := by
  refine ⟨n^2, ?_⟩
  rintro k ⟨A, hcard, hfinite, rfl⟩
  calc
    SimpleGraph.minEdgeDistToBipartite A ≤ A.edgeSet.ncard := minDist_le_edges A
    _ ≤ A.verts.ncard ^ 2 := ncard_edgeSet_le_sq A hfinite
    _ = n^2 := by rw [hcard]

/-- Translate the supremum bound into actual finite edge-deletion witnesses. -/
lemma local_deletions_of_max_bound (G : _root_.SimpleGraph V) (f : ℕ → ℕ)
    (h : ∀ n, G.maxSubgraphEdgeDistToBipartite n ≤ f n) :
    ∀ S : Finset V, ∃ E : Finset (Sym2 V), E.card ≤ f S.card ∧
      ((G.deleteEdges E).induce (S : Set V)).IsBipartite := by
  classical
  intro S
  let A : G.Subgraph := (⊤ : G.Subgraph).induce (S : Set V)
  have hA : A.verts.Finite := S.finite_toSet
  obtain ⟨E, hE, hb, hmin⟩ := exists_minimizer A
  have hEf : E.Finite := (finite_edgeSet A hA).subset hE
  have hbound : E.ncard ≤ f A.verts.ncard := by
    rw [hmin]
    exact (le_csSup (subgraphDists_bddAbove G A.verts.ncard)
      ⟨A, rfl, hA, rfl⟩).trans (h A.verts.ncard)
  refine ⟨hEf.toFinset, ?_, ?_⟩
  · rw [← Set.ncard_eq_toFinset_card E hEf]
    simpa [A] using hbound
  · apply hb.of_hom
    refine ⟨fun v => ⟨v.val, v.property⟩, ?_⟩
    intro v w hvw
    obtain ⟨hvw, hnot⟩ := _root_.SimpleGraph.deleteEdges_adj.mp hvw
    exact ⟨⟨v.property, w.property, hvw⟩, by simpa using hnot⟩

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
  obtain ⟨V, G, htop, hbound⟩ := h E74.slow E74.slow_tendsto
  have hc : G.Colorable 4 := E74.colorable_of_profile G
    (Erdos74.local_deletions_of_max_bound G E74.slow hbound)
  have hle := hc.chromaticNumber_le
  simp [htop] at hle
