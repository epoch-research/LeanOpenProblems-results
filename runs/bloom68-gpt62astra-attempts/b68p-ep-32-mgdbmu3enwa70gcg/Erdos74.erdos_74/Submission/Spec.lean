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

namespace E74

open Erdos74.SimpleGraph

/-- On `U`, the budget at `U.card` is realized by a finite set of ambient edges. -/
theorem localBudget {V : Type*} (G : SimpleGraph V) (f : ℕ → ℕ)
    (h : ∀ n, Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite G n ≤ f n) (U : Finset V) :
    ∃ D : Finset (Sym2 V), D.card ≤ f U.card ∧
      BicolOn (G.deleteEdges (D : Set (Sym2 V))) (U : Set V) := by
  classical
  have allEdges (A : G.Subgraph) : A.edgeSet.ncard ∈ edgeDistancesToBipartite A := by
    refine ⟨A.edgeSet, Set.Subset.rfl, ⟨SimpleGraph.Coloring.mk (fun _ => (0 : Fin 2)) ?_⟩, rfl⟩
    intro a b hab
    exact (hab.2 hab.1).elim

  -- Deleting all edges bounds the minimum uniformly at this vertex count.
  have hB : BddAbove (subgraphEdgeDistsToBipartite G U.card) := by
    refine ⟨U.card.choose 2, ?_⟩
    rintro k ⟨A, hcard, hfin, rfl⟩
    let _ := hfin.fintype
    calc
      minEdgeDistToBipartite A ≤ A.edgeSet.ncard := csInf_le' (allEdges A)
      _ ≤ A.coe.edgeSet.ncard := by
        rw [← A.image_coe_edgeSet_coe]
        exact Set.ncard_image_le
      _ = A.coe.edgeFinset.card := Set.ncard_eq_toFinset_card' _
      _ ≤ (Fintype.card A.verts).choose 2 := A.coe.card_edgeFinset_le_card_choose_two
      _ = _ := by simp [hcard]

  let A := (⊤ : G.Subgraph).induce (U : Set V)
  have hmin : minEdgeDistToBipartite A ≤ f U.card :=
    (le_csSup hB (show minEdgeDistToBipartite A ∈ subgraphEdgeDistsToBipartite G U.card from
      ⟨A, Set.ncard_coe_finset U, U.finite_toSet, rfl⟩)).trans (h _)
  obtain ⟨E, hE, ⟨c⟩, hcard⟩ := csInf_mem
    (show (edgeDistancesToBipartite A).Nonempty from ⟨_, allEdges A⟩)
  have hfin : E.Finite := by
    let _ : Fintype A.verts := U.finite_toSet.fintype
    rw [← A.image_coe_edgeSet_coe] at hE
    exact (A.coe.edgeSet.toFinite.image _).subset hE

  refine ⟨hfin.toFinset, ?_, ?_⟩
  · rw [← E.ncard_eq_toFinset_card hfin, hcard]
    exact hmin
  · rw [hfin.coe_toFinset]
    refine ⟨fun x => if hx : x ∈ (U : Set V) then c ⟨x, hx⟩ else 0, ?_⟩
    intro x y hx hy hxy
    simp only [dif_pos hx, dif_pos hy]
    obtain ⟨hG, hn⟩ := SimpleGraph.deleteEdges_adj.mp hxy
    exact c.valid ⟨⟨hx, hy, hG⟩, hn⟩

end E74

theorem Erdos74.erdos_74.disproof : ¬ (type_of% @Erdos74.erdos_74) := by
  intro h
  obtain ⟨V, G, htop, hloc⟩ := h E74.budget E74.tendsto_budget
  exact E74.finite_chromatic_of_budget G (E74.localBudget G E74.budget hloc) htop
