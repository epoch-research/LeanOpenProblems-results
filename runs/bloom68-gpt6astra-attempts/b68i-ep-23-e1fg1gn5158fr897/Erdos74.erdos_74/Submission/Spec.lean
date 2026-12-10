import FormalConjecturesUtil
import Submission.Forcing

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

namespace Erdos74.SpecBridge

universe u
variable {V : Type u} {G : _root_.SimpleGraph V}

/-- Unpack the set of attainable edge-deletion counts. -/
theorem edge_membership (A : G.Subgraph) (k : ℕ) :
    k ∈ Erdos74.SimpleGraph.edgeDistancesToBipartite A ↔
      ∃ E : Set (Sym2 V), E ⊆ A.edgeSet ∧
        (A.deleteEdges E).coe.IsBipartite ∧ E.ncard = k := by
  simp only [Erdos74.SimpleGraph.edgeDistancesToBipartite,
    Set.mem_ofPred_eq, exists_prop]

/-- Unpack the set whose supremum occurs in the problem. -/
theorem subgraph_membership (n k : ℕ) :
    k ∈ Erdos74.SimpleGraph.subgraphEdgeDistsToBipartite G n ↔
      ∃ A : G.Subgraph, A.verts.ncard = n ∧ A.verts.Finite ∧
        Erdos74.SimpleGraph.minEdgeDistToBipartite A = k := by
  simp only [Erdos74.SimpleGraph.subgraphEdgeDistsToBipartite,
    Set.mem_ofPred_eq, exists_prop]

/-- A finite vertex set supports only finitely many unordered pairs. -/
theorem edges_supported (A : G.Subgraph) :
    A.edgeSet ⊆ (fun p : V × V => s(p.1, p.2)) '' (A.verts ×ˢ A.verts) := by
  intro e he
  induction e using Sym2.ind with
  | h v w =>
      exact ⟨(v, w), ⟨A.edge_vert he, A.edge_vert (A.adj_symm he)⟩, rfl⟩

theorem edges_card_le_square (A : G.Subgraph) (hA : A.verts.Finite) :
    A.edgeSet.ncard ≤ A.verts.ncard ^ 2 := by
  calc
    A.edgeSet.ncard ≤
        ((fun p : V × V => s(p.1, p.2)) '' (A.verts ×ˢ A.verts)).ncard :=
      Set.ncard_le_ncard (edges_supported A) ((hA.prod hA).image _)
    _ ≤ (A.verts ×ˢ A.verts).ncard := Set.ncard_image_le (hA.prod hA)
    _ = A.verts.ncard ^ 2 := by rw [Set.ncard_prod, pow_two]

/-- The set defining the minimum is nonempty: deleting all edges suffices. -/
theorem delete_all_member (A : G.Subgraph) :
    A.edgeSet.ncard ∈ Erdos74.SimpleGraph.edgeDistancesToBipartite A := by
  apply (edge_membership A _).mpr
  refine ⟨A.edgeSet, Set.Subset.rfl, ?_, rfl⟩
  refine ⟨_root_.SimpleGraph.Coloring.mk (fun _ => (0 : Fin 2)) ?_⟩
  intro v w hvw
  exact (hvw.2 hvw.1).elim

theorem minimum_attained (A : G.Subgraph) :
    Erdos74.SimpleGraph.minEdgeDistToBipartite A ∈
      Erdos74.SimpleGraph.edgeDistancesToBipartite A :=
  Nat.sInf_mem ⟨_, delete_all_member A⟩

/-- The supremum is taken over a bounded set of natural numbers. -/
theorem subgraph_distances_bounded (G : _root_.SimpleGraph V) (n : ℕ) :
    BddAbove (Erdos74.SimpleGraph.subgraphEdgeDistsToBipartite G n) := by
  refine ⟨n ^ 2, ?_⟩
  intro k hk
  obtain ⟨A, hn, hf, rfl⟩ := (subgraph_membership n k).mp hk
  have hmin : Erdos74.SimpleGraph.minEdgeDistToBipartite A ≤ A.edgeSet.ncard :=
    Nat.sInf_le (delete_all_member A)
  exact hmin.trans (hn ▸ edges_card_le_square A hf)

/-- The extremal hypothesis gives actual finite deletion budgets on restrictions. -/
theorem budgets_of_maximum_bound (G : _root_.SimpleGraph V) (f : ℕ → ℕ)
    (hmax : ∀ n, Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite G n ≤ f n) :
    ∀ S : Finset V,
      Erdos74Proof.EdgeBudget (Erdos74Proof.restrict G (S : Set V)) (f S.card) := by
  intro S
  let A : G.Subgraph := (⊤ : G.Subgraph).induce (S : Set V)
  have hmem : Erdos74.SimpleGraph.minEdgeDistToBipartite A ∈
      Erdos74.SimpleGraph.subgraphEdgeDistsToBipartite G S.card :=
    (subgraph_membership S.card _).mpr ⟨A, by simp [A], S.finite_toSet, rfl⟩
  have hbound : Erdos74.SimpleGraph.minEdgeDistToBipartite A ≤ f S.card :=
    (le_csSup (subgraph_distances_bounded G S.card) hmem).trans (hmax S.card)
  obtain ⟨E, hE, hb, hc⟩ := (edge_membership A _).mp (minimum_attained A)
  exact (Erdos74Proof.edgeBudget_restrict_of_deleteEdges_isBipartite G
    (S : Set V) S.finite_toSet E hE hb).mono (hc.le.trans hbound)

end Erdos74.SpecBridge

theorem Erdos74.erdos_74.disproof : ¬ (type_of% @Erdos74.erdos_74) := by
  intro h
  obtain ⟨f, hf, hslow⟩ := Erdos74Proof.exists_slow_budget Erdos74Proof.witnessBound
  obtain ⟨V, G, hchrom, hmax⟩ := h f hf
  have hc : G.Colorable 4 := Erdos74Proof.hereditary_budget_colorable G f hslow
    (Erdos74.SpecBridge.budgets_of_maximum_bound G f hmax)
  exact (_root_.SimpleGraph.chromaticNumber_ne_top_iff_exists.mpr ⟨4, hc⟩) hchrom
