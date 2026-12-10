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

namespace Profile

lemma delete_all_bipartite {G : SimpleGraph V} (A : G.Subgraph) :
    (A.deleteEdges A.edgeSet).coe.IsBipartite := by
  refine ⟨Coloring.mk (fun _ => (0 : Fin 2)) ?_⟩
  intro a b hab
  exact False.elim (hab.2 hab.1)

lemma all_edges_mem {G : SimpleGraph V} (A : G.Subgraph) :
    A.edgeSet.ncard ∈ SimpleGraph.edgeDistancesToBipartite A :=
  ⟨A.edgeSet, Set.Subset.rfl, delete_all_bipartite A, rfl⟩

lemma min_le_edges {G : SimpleGraph V} (A : G.Subgraph) :
    SimpleGraph.minEdgeDistToBipartite A ≤ A.edgeSet.ncard :=
  Nat.sInf_le (all_edges_mem A)

lemma edges_subset_pairs {G : SimpleGraph V} (A : G.Subgraph) :
    A.edgeSet ⊆ (fun p : V × V => s(p.1, p.2)) '' (A.verts ×ˢ A.verts) := by
  intro e he
  induction e using Sym2.ind with
  | h a b => exact ⟨(a, b), ⟨A.edge_vert he, A.edge_vert he.symm⟩, rfl⟩

lemma edges_le_square {G : SimpleGraph V} (A : G.Subgraph) (hA : A.verts.Finite) :
    A.edgeSet.ncard ≤ A.verts.ncard * A.verts.ncard := by
  calc
    A.edgeSet.ncard ≤ ((fun p : V × V => s(p.1, p.2)) ''
        (A.verts ×ˢ A.verts)).ncard :=
      Set.ncard_le_ncard (edges_subset_pairs A) ((hA.prod hA).image _)
    _ ≤ (A.verts ×ˢ A.verts).ncard := Set.ncard_image_le (hA.prod hA)
    _ = _ := Set.ncard_prod

lemma distances_bddAbove (G : SimpleGraph V) (n : ℕ) :
    BddAbove (SimpleGraph.subgraphEdgeDistsToBipartite G n) := by
  refine ⟨n * n, ?_⟩
  rintro k ⟨A, hAn, hA, rfl⟩
  simpa [hAn] using (min_le_edges A).trans (edges_le_square A hA)

/-- Unpack the natural-number supremum and the attained minimum. Finiteness
of the vertices bounds the supremum by the square of the vertex count. -/
lemma budget_of_max_le (G : SimpleGraph V) (f : ℕ → ℕ)
    (h : ∀ n, G.maxSubgraphEdgeDistToBipartite n ≤ f n)
    (A : G.Subgraph) (hA : A.verts.Finite) :
    ∃ E : Set (Sym2 V), E ⊆ A.edgeSet ∧
      (A.deleteEdges E).coe.Colorable 2 ∧ E.ncard ≤ f A.verts.ncard := by
  have hmin : SimpleGraph.minEdgeDistToBipartite A ≤ f A.verts.ncard := by
    apply le_trans (le_csSup (distances_bddAbove G A.verts.ncard) ?_) (h A.verts.ncard)
    exact ⟨A, rfl, hA, rfl⟩
  obtain ⟨E, hE, hb, heq⟩ := Nat.sInf_mem
    (⟨_, all_edges_mem A⟩ : (SimpleGraph.edgeDistancesToBipartite A).Nonempty)
  exact ⟨E, hE, hb, heq ▸ hmin⟩

end Profile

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
  obtain ⟨V, G, htop, hbudget⟩ := h Erdos74Obstruction.slowBudget
    Erdos74Obstruction.slowBudget_tendsto
  have hcolor : G.Colorable 3 := Erdos74Obstruction.colorable_of_slow_budget G
    (Erdos74.Profile.budget_of_max_le G Erdos74Obstruction.slowBudget hbudget)
  exact (SimpleGraph.chromaticNumber_ne_top_iff_exists.mpr ⟨3, hcolor⟩) htop
