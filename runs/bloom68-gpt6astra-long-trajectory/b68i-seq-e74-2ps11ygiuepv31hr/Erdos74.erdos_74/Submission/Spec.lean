import FormalConjecturesUtil
import Submission.Consequence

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

/- Faithful passage from the original extremal definitions to finite cuts. -/

namespace SpecBridge

variable {G : SimpleGraph V}

/-- Finite vertex sets give finite ambient edge sets, even when `V` is infinite. -/
theorem edgeSet_finite (A : G.Subgraph) (hA : A.verts.Finite) : A.edgeSet.Finite := by
  classical
  let : Fintype A.verts := hA.fintype
  rw [← A.image_coe_edgeSet_coe]
  exact (Set.toFinite A.coe.edgeSet).image _

/-- The ambient edge count has the usual binomial bound. -/
theorem edgeSet_ncard_le_choose (A : G.Subgraph) (hA : A.verts.Finite) :
    A.edgeSet.ncard ≤ A.verts.ncard.choose 2 := by
  classical
  let : Fintype A.verts := hA.fintype
  calc
    A.edgeSet.ncard =
        (Sym2.map (Subtype.val : A.verts → V) '' A.coe.edgeSet).ncard := by
      rw [A.image_coe_edgeSet_coe]
    _ ≤ A.coe.edgeSet.ncard := Set.ncard_image_le (Set.toFinite _)
    _ = A.coe.edgeFinset.card := Set.ncard_eq_toFinset_card' _
    _ ≤ (Fintype.card A.verts).choose 2 :=
      SimpleGraph.card_edgeFinset_le_card_choose_two
    _ = A.verts.ncard.choose 2 := by rw [Set.fintypeCard_eq_ncard]

/-- Deleting all edges leaves a bipartite graph, without any finiteness assumption. -/
theorem delete_all_edges_bipartite (A : G.Subgraph) :
    IsBipartite (A.deleteEdges A.edgeSet).coe := by
  apply E74.bip_iff_isBipartite.mp
  refine ⟨fun _ => false, ?_⟩
  intro x y hxy
  exact (hxy.2 hxy.1).elim

/-- In particular the set used in the original `sInf` is nonempty. -/
theorem edgeDistances_nonempty (A : G.Subgraph) :
    (SimpleGraph.edgeDistancesToBipartite A).Nonempty := by
  exact ⟨A.edgeSet.ncard, A.edgeSet, Set.Subset.rfl, delete_all_edges_bipartite A, rfl⟩

/-- The minimum in the original definition is an admissible deletion count. -/
theorem minEdgeDist_mem (A : G.Subgraph) :
    SimpleGraph.minEdgeDistToBipartite A ∈ SimpleGraph.edgeDistancesToBipartite A :=
  Nat.sInf_mem (edgeDistances_nonempty A)

/-- Deleting every edge bounds the original minimum. -/
theorem minEdgeDist_le_edgeSet_ncard (A : G.Subgraph) :
    SimpleGraph.minEdgeDistToBipartite A ≤ A.edgeSet.ncard := by
  apply Nat.sInf_le
  exact ⟨A.edgeSet, Set.Subset.rfl, delete_all_edges_bipartite A, rfl⟩

/-- On finitely many vertices an optimal deletion set is finite and has exactly
    the original minimum cardinality. -/
theorem exists_optimal_edgeDeletion (A : G.Subgraph) (hA : A.verts.Finite) :
    ∃ E : Set (Sym2 V), E ⊆ A.edgeSet ∧ E.Finite ∧
      IsBipartite (A.deleteEdges E).coe ∧
      E.ncard = SimpleGraph.minEdgeDistToBipartite A := by
  obtain ⟨E, hEA, hB, hcard⟩ := minEdgeDist_mem A
  exact ⟨E, hEA, (edgeSet_finite A hA).subset hEA, hB, hcard⟩

/-- The original size-`n` profile is bounded above, so its `sSup` is faithful. -/
theorem subgraphEdgeDists_bddAbove (G : SimpleGraph V) (n : ℕ) :
    BddAbove (SimpleGraph.subgraphEdgeDistsToBipartite G n) := by
  refine ⟨n.choose 2, ?_⟩
  rintro k ⟨A, hcard, hA, rfl⟩
  exact (minEdgeDist_le_edgeSet_ncard A).trans
    (by simpa only [hcard] using edgeSet_ncard_le_choose A hA)

/-- Every finite subgraph's true minimum is below the original maximum profile. -/
theorem minEdgeDist_le_max (A : G.Subgraph) (hA : A.verts.Finite) :
    SimpleGraph.minEdgeDistToBipartite A ≤
      G.maxSubgraphEdgeDistToBipartite A.verts.ncard := by
  exact le_csSup (subgraphEdgeDists_bddAbove G A.verts.ncard) ⟨A, rfl, hA, rfl⟩

/-- Pull an optimal ambient deletion set back to the native vertex subtype. -/
theorem hasCut_coe_minEdgeDist (A : G.Subgraph) (hA : A.verts.Finite) :
    E74.HasCut A.coe (SimpleGraph.minEdgeDistToBipartite A) := by
  classical
  obtain ⟨E, _hEA, hE, hB, hcard⟩ := exists_optimal_edgeDeletion A hA
  let F : Finset (Sym2 A.verts) :=
    E74.Compactness.pullEdges (Function.Embedding.subtype (· ∈ A.verts)) hE.toFinset
  refine ⟨F, ?_, ?_⟩
  · calc
      F.card ≤ hE.toFinset.card := E74.Compactness.card_pullEdges_le _ _
      _ = E.ncard := (Set.ncard_eq_toFinset_card E hE).symm
      _ = SimpleGraph.minEdgeDistToBipartite A := hcard
  · obtain ⟨c, hc⟩ := E74.bip_iff_isBipartite.mpr hB
    apply E74.bipOff_iff.mpr
    refine ⟨c, ?_⟩
    intro x y hxy hnot
    apply hc
    refine ⟨hxy, ?_⟩
    intro he
    apply hnot
    change s(x, y) ∈ E74.Compactness.pullEdges _ hE.toFinset
    rw [E74.Compactness.mem_pullEdges]
    exact hE.mem_toFinset.mpr he

end SpecBridge

/-- A bound on the original maximum deletion profile supplies the finite cuts
    required by the checked finite-subgraph argument, in every vertex universe. -/
theorem hasCut_on_of_maxSubgraphEdgeDistToBipartite_le
    (G : SimpleGraph V) (f : ℕ → ℕ)
    (h : ∀ n, G.maxSubgraphEdgeDistToBipartite n ≤ f n) :
    ∀ s : Finset V, E74.HasCut (E74.on G (s : Set V)) (f s.card) := by
  intro s
  let A : G.Subgraph := (⊤ : G.Subgraph).induce (s : Set V)
  have hA : A.verts.Finite := s.finite_toSet
  have hcard : A.verts.ncard = s.card := Set.ncard_coe_finset s
  have hmin : SimpleGraph.minEdgeDistToBipartite A ≤ f s.card := by
    calc
      SimpleGraph.minEdgeDistToBipartite A ≤
          G.maxSubgraphEdgeDistToBipartite A.verts.ncard :=
        SpecBridge.minEdgeDist_le_max A hA
      _ = G.maxSubgraphEdgeDistToBipartite s.card := by rw [hcard]
      _ ≤ f s.card := h s.card
  apply (E74.Compactness.hasCut_on_iff_induce G (s : Set V) (f s.card)).mpr
  rw [SimpleGraph.induce_eq_coe_induce_top]
  exact (SpecBridge.hasCut_coe_minEdgeDist A hA).mono_bound hmin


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
  obtain ⟨V, G, hchrom, hbound⟩ := h E74.counterBudget E74.counterBudget_tendsto
  exact E74.chromaticNumber_ne_top_of_counterBudget G
    (Erdos74.hasCut_on_of_maxSubgraphEdgeDistToBipartite_le G E74.counterBudget hbound)
    hchrom
