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

lemma delete_all_isBipartite {G : SimpleGraph V} (A : G.Subgraph) :
    (A.deleteEdges A.edgeSet).coe.IsBipartite := by
  refine ⟨SimpleGraph.Coloring.mk (fun _ => 0) ?_⟩
  intro v w hvw
  exact False.elim (hvw.2 hvw.1)

lemma edgeDistances_nonempty {G : SimpleGraph V} (A : G.Subgraph) :
    (SimpleGraph.edgeDistancesToBipartite A).Nonempty := by
  exact ⟨A.edgeSet.ncard, A.edgeSet, Set.Subset.rfl, delete_all_isBipartite A, rfl⟩

lemma minDist_le_edge_ncard {G : SimpleGraph V} (A : G.Subgraph) :
    (SimpleGraph.minEdgeDistToBipartite A) ≤ A.edgeSet.ncard := by
  exact csInf_le' ⟨A.edgeSet, Set.Subset.rfl, delete_all_isBipartite A, rfl⟩

lemma edgeSet_subset_pairs {G : SimpleGraph V} (A : G.Subgraph) :
    A.edgeSet ⊆ (fun p : V × V => s(p.1, p.2)) '' (A.verts ×ˢ A.verts) := by
  intro e he
  induction e using Sym2.ind with
  | h v w =>
    exact ⟨(v, w), ⟨A.edge_vert he, A.edge_vert he.symm⟩, rfl⟩

lemma finite_edges_of_finite_verts {G : SimpleGraph V} (A : G.Subgraph)
    (hA : A.verts.Finite) : A.edgeSet.Finite := by
  exact ((hA.prod hA).image _).subset (edgeSet_subset_pairs A)

lemma edge_ncard_le_square {G : SimpleGraph V} (A : G.Subgraph)
    (hA : A.verts.Finite) : A.edgeSet.ncard ≤ A.verts.ncard * A.verts.ncard := by
  calc
    A.edgeSet.ncard ≤ ((fun p : V × V => s(p.1, p.2)) '' (A.verts ×ˢ A.verts)).ncard :=
      Set.ncard_le_ncard (edgeSet_subset_pairs A) ((hA.prod hA).image _)
    _ ≤ (A.verts ×ˢ A.verts).ncard := Set.ncard_image_le (hA.prod hA)
    _ = _ := Set.ncard_prod

lemma subgraphDists_bddAbove (G : SimpleGraph V) (n : ℕ) :
    BddAbove (G.subgraphEdgeDistsToBipartite n) := by
  refine ⟨n * n, ?_⟩
  rintro k ⟨A, hn, hA, rfl⟩
  simpa only [hn] using (minDist_le_edge_ncard A).trans (edge_ncard_le_square A hA)

/-- Convert an unordered-edge deletion bound into ordered exceptional pairs for `BipOn`. -/
lemma ordered_deletions_of_max_bounds (G : SimpleGraph V) (f : ℕ → ℕ)
    (h : ∀ n, G.maxSubgraphEdgeDistToBipartite n ≤ f n) :
    ∀ S : Finset V, ∃ D : Finset (V × V),
      D.card ≤ 4 * f S.card ∧ Erdos74Proof.BipOn G D (S : Set V) := by
  classical
  intro S
  let A : G.Subgraph := (⊤ : G.Subgraph).induce (S : Set V)
  have hA : A.verts.Finite := S.finite_toSet
  have hAn : A.verts.ncard = S.card := by simp [A]
  have hmax : SimpleGraph.minEdgeDistToBipartite A ≤
      G.maxSubgraphEdgeDistToBipartite S.card := by
    exact le_csSup (subgraphDists_bddAbove G S.card) ⟨A, hAn, hA, rfl⟩
  have hmin : SimpleGraph.minEdgeDistToBipartite A ≤ f S.card :=
    hmax.trans (h S.card)
  obtain ⟨E, hE, hb, heq⟩ := csInf_mem (edgeDistances_nonempty A)
  have hcard : E.ncard ≤ f S.card := heq.le.trans hmin
  have hEfin : E.Finite := (finite_edges_of_finite_verts A hA).subset hE
  let : Fintype E := hEfin.fintype
  let D : Finset (V × V) :=
    E.toFinset.biUnion (fun e : Sym2 V => e.toFinset.product e.toFinset)
  have hDcard : D.card ≤ 4 * E.ncard := by
    calc
      D.card ≤ E.toFinset.card * 4 := by
        apply Finset.card_biUnion_le_card_mul
        intro e he
        have he2 : e.toFinset.card ≤ 2 := by
          rw [Sym2.card_toFinset]
          split <;> norm_num
        rw [Finset.product_eq_sprod, Finset.card_product]
        exact Nat.mul_le_mul he2 he2
      _ = 4 * E.ncard := by
        rw [← Set.ncard_eq_toFinset_card' E, Nat.mul_comm]
  have hmem : ∀ {v w : V}, s(v, w) ∈ E → (v, w) ∈ D := by
    intro v w hvw
    apply Finset.mem_biUnion.mpr
    exact ⟨s(v, w), by simpa using hvw, by simp⟩
  refine ⟨D, hDcard.trans (Nat.mul_le_mul_left 4 hcard), ?_⟩
  obtain ⟨c⟩ := hb
  let b : V → Bool := fun v =>
    if hv : v ∈ (S : Set V) then finTwoEquiv (c ⟨v, hv⟩) else false
  refine ⟨b, ?_⟩
  intro v w hv hw hadj hnot
  have hcol : c ⟨v, hv⟩ ≠ c ⟨w, hw⟩ := by
    apply c.valid
    exact ⟨⟨hv, hw, hadj⟩, fun he => hnot (hmem he)⟩
  intro heq
  apply hcol
  apply finTwoEquiv.injective
  simpa only [b, dif_pos hv, dif_pos hw] using heq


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
  obtain ⟨V, G, hχ, hb⟩ := h Erdos74Proof.budget Erdos74Proof.tendsto_budget
  have hc : G.Colorable 4 := Erdos74Proof.colorable_of_rawBudget G (by
    intro S
    obtain ⟨D, hD, hBip⟩ :=
      Erdos74.ordered_deletions_of_max_bounds G Erdos74Proof.budget hb S
    exact ⟨D, hD.trans (Erdos74Proof.four_mul_budget_le S.card), hBip⟩)
  have hn := hc.chromaticNumber_le
  rw [hχ] at hn
  exact (ENat.natCast_lt_top 4).not_ge hn
