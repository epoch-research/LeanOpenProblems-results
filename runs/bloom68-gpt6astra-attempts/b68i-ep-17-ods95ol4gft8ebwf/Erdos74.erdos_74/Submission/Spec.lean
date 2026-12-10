import FormalConjecturesUtil
import Submission.Witness
import Submission.Inverse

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


namespace Erdos74Proof

open Erdos74

universe u v
variable {V : Type u} {G : SimpleGraph V}

/-- Every subgraph edge is represented by a pair of its vertices. -/
lemma bridge_edgeSet_subset_pair_image (A : G.Subgraph) :
    A.edgeSet ⊆ (fun p : V × V => s(p.1, p.2)) '' (A.verts ×ˢ A.verts) := by
  intro e he
  induction e using Sym2.ind with
  | h x y => exact ⟨(x, y), ⟨A.edge_vert he, A.edge_vert he.symm⟩, rfl⟩

lemma bridge_finite_edgeSet (A : G.Subgraph) (hA : A.verts.Finite) : A.edgeSet.Finite :=
  ((hA.prod hA).image _).subset (bridge_edgeSet_subset_pair_image A)

lemma bridge_edgeSet_ncard_le (A : G.Subgraph) (hA : A.verts.Finite) :
    A.edgeSet.ncard ≤ A.verts.ncard ^ 2 := by
  calc
    A.edgeSet.ncard
      ≤ ((fun p : V × V => s(p.1, p.2)) '' (A.verts ×ˢ A.verts)).ncard :=
        Set.ncard_le_ncard (bridge_edgeSet_subset_pair_image A) ((hA.prod hA).image _)
    _ ≤ (A.verts ×ˢ A.verts).ncard := Set.ncard_image_le (hA.prod hA)
    _ = A.verts.ncard ^ 2 := by rw [Set.ncard_prod, pow_two]

lemma bridge_delete_all_bipartite (A : G.Subgraph) :
    (A.deleteEdges A.edgeSet).coe.IsBipartite := by
  have h : (A.deleteEdges A.edgeSet).coe = ⊥ := by
    ext x y
    simp only [Subgraph.coe_adj, Subgraph.deleteEdges_adj, Subgraph.mem_edgeSet,
      bot_adj, and_not_self]
  rw [h]
  exact (colorable_one_iff.mpr rfl).mono (by decide)

lemma bridge_edgeDistances_nonempty (A : G.Subgraph) :
    (Erdos74.SimpleGraph.edgeDistancesToBipartite A).Nonempty :=
  ⟨_, A.edgeSet, Set.Subset.rfl, bridge_delete_all_bipartite A, rfl⟩

lemma bridge_min_le_edgeSet_ncard (A : G.Subgraph) :
    Erdos74.SimpleGraph.minEdgeDistToBipartite A ≤ A.edgeSet.ncard :=
  Nat.sInf_le ⟨A.edgeSet, Set.Subset.rfl, bridge_delete_all_bipartite A, rfl⟩

/-- The supremum in the specification is an actual finite natural-number bound. -/
lemma bridge_subgraphDistances_bddAbove (n : ℕ) :
    BddAbove (Erdos74.SimpleGraph.subgraphEdgeDistsToBipartite G n) := by
  refine ⟨n ^ 2, ?_⟩
  rintro k ⟨A, hAn, hA, rfl⟩
  exact (bridge_min_le_edgeSet_ncard A).trans (hAn ▸ bridge_edgeSet_ncard_le A hA)

lemma bridge_min_le_max (A : G.Subgraph) (hA : A.verts.Finite) :
    Erdos74.SimpleGraph.minEdgeDistToBipartite A ≤
      Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite G A.verts.ncard :=
  le_csSup (bridge_subgraphDistances_bddAbove A.verts.ncard) ⟨A, rfl, hA, rfl⟩

lemma bridge_min_le_iff_exists_edges (A : G.Subgraph) (k : ℕ) :
    Erdos74.SimpleGraph.minEdgeDistToBipartite A ≤ k ↔
      ∃ E : Set (Sym2 V), E ⊆ A.edgeSet ∧
        (A.deleteEdges E).coe.IsBipartite ∧ E.ncard ≤ k := by
  constructor
  · intro h
    obtain ⟨E, hE, hB, hc⟩ := Nat.sInf_mem (bridge_edgeDistances_nonempty A)
    exact ⟨E, hE, hB, hc ▸ h⟩
  · rintro ⟨E, hE, hB, hc⟩
    have hmem : E.ncard ∈ Erdos74.SimpleGraph.edgeDistancesToBipartite A :=
      ⟨E, hE, hB, rfl⟩
    exact (Nat.sInf_le hmem).trans hc

/-- Pulling a bipartite deletion coloring back along an injective image bounds `tau`. -/
lemma bridge_tau_le_min_of_injective {W : Type v}
    (J : SimpleGraph W) (A : G.Subgraph) (f : W → V)
    (hf : Function.Injective f)
    (hAdj : ∀ ⦃x y⦄, J.Adj x y → A.Adj (f x) (f y))
    (hA : A.verts.Finite) : tau J ≤ Erdos74.SimpleGraph.minEdgeDistToBipartite A := by
  obtain ⟨E, hE, hBip, hc⟩ := Nat.sInf_mem (bridge_edgeDistances_nonempty A)
  calc
    tau J ≤ E.ncard := tau_le_deletions_of_injective J A f hf hAdj E
      ((bridge_finite_edgeSet A hA).subset hE) hBip
    _ = Erdos74.SimpleGraph.minEdgeDistToBipartite A := hc

/-- Realize a spanning witness with its finite support as an actual subgraph. -/
def bridge_supportedSubgraph {W : Type v} {K : SimpleGraph W}
    (J : SimpleGraph W) (S : Set W) (hJK : J ≤ K)
    (hS : ∀ ⦃x y⦄, J.Adj x y → x ∈ S ∧ y ∈ S) : K.Subgraph where
  verts := S
  Adj := J.Adj
  adj_sub := fun h => hJK h
  edge_vert := fun h => (hS h).1
  symm := J.symm

/-- Every finite graph embedded in a graph with the inverse local budget is 3-colorable. -/
theorem threeColorable_of_injective_hom_local_budget (B : ℕ → ℕ)
    (hB : BoundedWitnessProperty.{v} B)
    (hbudget : ∀ n, Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite G n ≤ witnessBudget B n)
    {W : Type v} [Finite W] (K : SimpleGraph W) (f : K →g G)
    (hf : Function.Injective f) : ThreeColorable K := by
  by_contra hK
  obtain ⟨J, S, hJK, hSf, hS, ht, hcard⟩ := hB W K hK
  let H : K.Subgraph := bridge_supportedSubgraph J S hJK hS
  let A : G.Subgraph := H.map f
  have hA : A.verts.Finite := hSf.image f
  have hcardA : A.verts.ncard ≤ B (tau J) := by
    calc
      A.verts.ncard = S.ncard := Set.ncard_image_of_injective S hf
      _ ≤ B (tau J) := hcard
  have hAdj : ∀ ⦃x y⦄, J.Adj x y → A.Adj (f x) (f y) := by
    intro x y hxy
    exact ⟨x, y, hxy, rfl, rfl⟩
  have hle : tau J ≤ witnessBudget B A.verts.ncard :=
    (bridge_tau_le_min_of_injective J A f hf hAdj hA).trans
      ((bridge_min_le_max A hA).trans (hbudget _))
  have hlt := witnessBudget_lt B ht hcardA
  omega

/-- Finite-subgraph compactness upgrades the local witness contradiction to a coloring of `G`. -/
theorem colorable_of_boundedWitness (B : ℕ → ℕ) (hB : BoundedWitnessProperty.{u} B)
    (G : SimpleGraph V)
    (hbudget : ∀ n, Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite G n ≤ witnessBudget B n) :
    G.Colorable 3 := by
  classical
  apply SimpleGraph.nonempty_hom_of_forall_finite_subgraph_hom
  intro A hA
  letI : Fintype A.verts := hA.fintype
  exact ((threeColorable_iff A.coe).mp
    (threeColorable_of_injective_hom_local_budget B hB hbudget A.coe A.hom
      Subgraph.hom_injective)).some

/-- Any finite witness-size bound refutes the original universal slow-budget assertion. -/
theorem disproof_of_boundedWitness (B : ℕ → ℕ) (hB : BoundedWitnessProperty.{u} B) :
    ¬ (type_of% @Erdos74.erdos_74.{u}) := by
  intro h
  obtain ⟨W, G, hchrom, hbudget⟩ := h (witnessBudget B) (witnessBudget_tendsto B)
  have hc := colorable_of_boundedWitness B hB G hbudget
  exact (SimpleGraph.chromaticNumber_ne_top_iff_exists.mpr ⟨3, hc⟩) hchrom

end Erdos74Proof

theorem Erdos74.erdos_74.disproof : ¬ (type_of% @Erdos74.erdos_74) := by
  exact Erdos74Proof.disproof_of_boundedWitness
    Erdos74Proof.witnessBound Erdos74Proof.boundedWitness_property
