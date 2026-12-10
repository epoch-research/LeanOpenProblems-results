import FormalConjecturesUtil
import Submission.Layers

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

open Erdos74

variable {V : Type*}

/-- Deleting all edges is always feasible, so the natural-number infimum is attained. -/
private theorem allEdges_mem {G : SimpleGraph V} (A : G.Subgraph) :
    A.edgeSet.ncard ∈ SimpleGraph.edgeDistancesToBipartite A := by
  refine ⟨A.edgeSet, Set.Subset.rfl, ⟨Coloring.mk (fun _ => 0) ?_⟩, rfl⟩
  exact fun {_ _} h => False.elim (h.2 h.1)

/-- For each order the supremum is over a bounded set of natural numbers. -/
private theorem profile_bdd (G : SimpleGraph V) (n : ℕ) :
    BddAbove (G.subgraphEdgeDistsToBipartite n) := by
  classical
  refine ⟨n.choose 2, ?_⟩
  rintro _ ⟨A, rfl, hf, rfl⟩
  apply (Nat.sInf_le (allEdges_mem A)).trans
  let : Fintype A.verts := hf.fintype
  rw [← A.image_coe_edgeSet_coe,
    Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective),
    ← Set.fintypeCard_eq_ncard, ← Set.fintypeCard_eq_ncard, A.coe.card_edgeSet]
  exact A.coe.card_edgeFinset_le_card_choose_two

/-- Specialize the maximum bound to the subgraph induced on a given finite set. -/
private theorem local_deletion (G : SimpleGraph V) (s : Finset V) (k : ℕ)
    (h : G.maxSubgraphEdgeDistToBipartite s.card ≤ k) :
    ∃ D : Finset (Sym2 V), D.card ≤ k ∧
      ((G.deleteEdges (D : Set (Sym2 V))).induce (s : Set V)).Colorable 2 := by
  classical
  let A := (⊤ : G.Subgraph).induce (s : Set V)
  have hm : SimpleGraph.minEdgeDistToBipartite A ≤ G.maxSubgraphEdgeDistToBipartite s.card :=
    le_csSup (profile_bdd G s.card) ⟨A, Set.ncard_coe_finset s, s.finite_toSet, rfl⟩
  have hmem : SimpleGraph.minEdgeDistToBipartite A ∈ SimpleGraph.edgeDistancesToBipartite A :=
    Nat.sInf_mem ⟨_, allEdges_mem A⟩
  obtain ⟨E, hE, hb, heq⟩ := hmem
  have hf : A.verts.Finite := s.finite_toSet
  let : Fintype A.verts := hf.fintype
  have hf' : A.edgeSet.Finite := by
    rw [← A.image_coe_edgeSet_coe]
    exact (Set.toFinite A.coe.edgeSet).image _
  let hfin := hf'.subset hE
  refine ⟨hfin.toFinset, ?_, ?_⟩
  · rw [← Set.ncard_eq_toFinset_card E hfin]
    exact heq.le.trans (hm.trans h)
  · rw [Set.Finite.coe_toFinset]
    apply Colorable.mono_left (G' := (A.deleteEdges E).coe) _ hb
    intro x y hxy
    have ha := deleteEdges_adj.mp hxy
    exact ⟨⟨x.property, y.property, ha.1⟩, ha.2⟩

/-- Invert the sequence of test sizes: stay below budget `i` up to its test size,
yet eventually exceed any fixed budget. -/
private noncomputable def slowBudget (n : ℕ) : ℕ :=
  sInf {i : ℕ | n ≤ max i (testSize i)}

private theorem slowBudget_le {n i : ℕ} (hn : n ≤ testSize i) : slowBudget n ≤ i :=
  Nat.sInf_le (s := {j : ℕ | n ≤ max j (testSize j)}) (hn.trans (le_max_right ..))

private theorem slowBudget_tendsto : Tendsto slowBudget atTop atTop := by
  refine tendsto_atTop_atTop.mpr fun k => ?_
  obtain ⟨M, hM⟩ := ((Set.finite_le_nat k).image (fun j => max j (testSize j))).bddAbove
  refine ⟨M + 1, fun n hn => ?_⟩
  let T := {j : ℕ | n ≤ max j (testSize j)}
  have hT : T.Nonempty := ⟨n, (le_max_left .. : n ≤ max n (testSize n))⟩
  have hmin : n ≤ max (slowBudget n) (testSize (slowBudget n)) := Nat.sInf_mem hT
  by_contra! hlt
  have := hM (Set.mem_image_of_mem (fun j => max j (testSize j)) hlt.le)
  omega

end E74

theorem Erdos74.erdos_74.disproof : ¬ (type_of% @Erdos74.erdos_74) := by
  intro h
  obtain ⟨V, G, htop, hbound⟩ := h E74.slowBudget E74.slowBudget_tendsto
  have hc : G.Colorable 6 := E74.colorable_of_local_tests G fun i s hs =>
    E74.local_deletion G s i ((hbound s.card).trans (E74.slowBudget_le hs))
  exact (chromaticNumber_ne_top_iff_exists.mpr ⟨6, hc⟩) htop
