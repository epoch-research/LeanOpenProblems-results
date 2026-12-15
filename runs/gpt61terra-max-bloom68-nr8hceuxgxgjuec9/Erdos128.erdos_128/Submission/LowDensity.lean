import FormalConjecturesUtil

/-!
# Sparse induced half of a low-density graph

The arguments in this file are independent of the problem statement.  We double-count
pairs consisting of an edge and a fixed-size vertex set containing its endpoints.
-/

namespace Erdos128LowDensity

open Finset
open scoped BigOperators

variable {V : Type*} [Fintype V]

/-- An induced edge set is counted by the original edges whose endpoints lie in the set. -/
theorem induced_edges_as_filter [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (s : Finset V) :
    (G.induce (s : Set V)).edgeSet.ncard =
      {e ∈ G.edgeFinset | e.toFinset ⊆ s}.card := by
  classical
  rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset,
    SimpleGraph.card_filter_edgeFinset_toFinset_subset]

/-- The exact sum of the numbers of edges over all `k`-vertex induced subgraphs. -/
theorem sum_induced_edges (G : SimpleGraph V) {k : ℕ} (hk : 2 ≤ k) :
    (∑ s ∈ (Finset.univ : Finset V).powersetCard k,
      (G.induce (s : Set V)).edgeSet.ncard) =
        G.edgeSet.ncard * (Fintype.card V - 2).choose (k - 2) := by
  classical
  let B := (Finset.univ : Finset V).powersetCard k
  calc
    (∑ s ∈ B, (G.induce (s : Set V)).edgeSet.ncard)
        = ∑ s ∈ B, ∑ e ∈ G.edgeFinset, if e.toFinset ⊆ s then 1 else 0 := by
          apply Finset.sum_congr rfl
          intro s hs
          rw [induced_edges_as_filter, Finset.card_eq_sum_ones, Finset.sum_filter]
    _ = ∑ e ∈ G.edgeFinset, ∑ s ∈ B, if e.toFinset ⊆ s then 1 else 0 := by
          rw [Finset.sum_comm]
    _ = ∑ _e ∈ G.edgeFinset, (Fintype.card V - 2).choose (k - 2) := by
          apply Finset.sum_congr rfl
          intro e he
          rw [← Finset.sum_filter, ← Finset.card_eq_sum_ones]
          have hecard : e.toFinset.card = 2 :=
            G.card_toFinset_mem_edgeFinset ⟨e, he⟩
          rw [Finset.card_filter_powersetCard_subset e.toFinset Finset.univ k
            (Finset.subset_univ _) (by omega), Finset.card_univ, hecard]
    _ = G.edgeSet.ncard * (Fintype.card V - 2).choose (k - 2) := by
          simp [← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset]

/-- An induced graph on fewer than two vertices has no edges. -/
theorem induced_edges_eq_zero_of_card_lt_two (G : SimpleGraph V) (s : Finset V)
    (hs : s.card < 2) : (G.induce (s : Set V)).edgeSet.ncard = 0 := by
  classical
  rw [induced_edges_as_filter, Finset.card_eq_zero]
  apply Finset.filter_eq_empty_iff.mpr
  intro e he hsub
  have hecard : e.toFinset.card = 2 := G.card_toFinset_mem_edgeFinset ⟨e, he⟩
  have hle := Finset.card_le_card hsub
  omega

/-- Twice the number of two-element subsets is the number of ordered pairs
of distinct elements. -/
theorem two_mul_choose_two (n : ℕ) : 2 * n.choose 2 = n * (n - 1) := by
  calc
    2 * n.choose 2 = (n * (n - 1) / 2) * 2 := by
      rw [Nat.choose_two_right, Nat.mul_comm]
    _ = n * (n - 1) := Nat.div_mul_cancel (Nat.even_mul_pred_self n).two_dvd

/-- The exact averaging identity, in a division-free form valid even when `k < 2`
or `k > n`. -/
theorem sum_induced_edges_mul_choose (G : SimpleGraph V) (k : ℕ) :
    (Fintype.card V).choose 2 *
        (∑ s ∈ (Finset.univ : Finset V).powersetCard k,
          (G.induce (s : Set V)).edgeSet.ncard) =
      (Fintype.card V).choose k * (k.choose 2 * G.edgeSet.ncard) := by
  classical
  by_cases htwo : 2 ≤ k
  · rw [sum_induced_edges G htwo]
    calc
      (Fintype.card V).choose 2 *
          (G.edgeSet.ncard * (Fintype.card V - 2).choose (k - 2)) =
          G.edgeSet.ncard * ((Fintype.card V).choose 2 *
            (Fintype.card V - 2).choose (k - 2)) := by ac_rfl
      _ = G.edgeSet.ncard * ((Fintype.card V).choose k * k.choose 2) := by
            rw [Nat.choose_mul htwo]
      _ = _ := by ac_rfl
  · have hzero :
        (∑ s ∈ (Finset.univ : Finset V).powersetCard k,
          (G.induce (s : Set V)).edgeSet.ncard) = 0 := by
      apply Finset.sum_eq_zero
      intro s hs
      apply induced_edges_eq_zero_of_card_lt_two G s
      have hs_card := (Finset.mem_powersetCard.mp hs).2
      omega
    rw [hzero, Nat.choose_eq_zero_of_lt (by omega : k < 2)]
    simp

/-- Cross-multiplied version of the exact average
`|E(G)| * k * (k - 1) / (n * (n - 1))`. -/
theorem sum_induced_edges_mul_pairs (G : SimpleGraph V) (k : ℕ) :
    (Fintype.card V) * (Fintype.card V - 1) *
        (∑ s ∈ (Finset.univ : Finset V).powersetCard k,
          (G.induce (s : Set V)).edgeSet.ncard) =
      (Fintype.card V).choose k * (G.edgeSet.ncard * k * (k - 1)) := by
  have h := sum_induced_edges_mul_choose G k
  calc
    _ = 2 * ((Fintype.card V).choose 2 *
        (∑ s ∈ (Finset.univ : Finset V).powersetCard k,
          (G.induce (s : Set V)).edgeSet.ncard)) := by
            rw [← two_mul_choose_two (Fintype.card V)]
            ring
    _ = 2 * ((Fintype.card V).choose k * (k.choose 2 * G.edgeSet.ncard)) := by rw [h]
    _ = (Fintype.card V).choose k * (G.edgeSet.ncard * (2 * k.choose 2)) := by ring
    _ = _ := by rw [two_mul_choose_two]; ring


/-- For every feasible size `k`, some induced subgraph has no more edges than the
uniform average.  The binomial-coefficient form avoids division and also covers
`n < 2`. -/
theorem exists_induced_edges_le_average (G : SimpleGraph V) {k : ℕ}
    (hk : k ≤ Fintype.card V) :
    ∃ s : Finset V, s.card = k ∧
      (Fintype.card V).choose 2 * (G.induce (s : Set V)).edgeSet.ncard ≤
        k.choose 2 * G.edgeSet.ncard := by
  classical
  let B := (Finset.univ : Finset V).powersetCard k
  have hB : B.Nonempty := Finset.powersetCard_nonempty.mpr (by simpa using hk)
  have hsum :
      (∑ s ∈ B, (Fintype.card V).choose 2 *
        (G.induce (s : Set V)).edgeSet.ncard) =
      (∑ _s ∈ B, k.choose 2 * G.edgeSet.ncard) := by
    calc
      (∑ s ∈ B, (Fintype.card V).choose 2 *
          (G.induce (s : Set V)).edgeSet.ncard) =
          (Fintype.card V).choose 2 *
            (∑ s ∈ B, (G.induce (s : Set V)).edgeSet.ncard) := by
              rw [Finset.mul_sum]
      _ = (Fintype.card V).choose k * (k.choose 2 * G.edgeSet.ncard) :=
            sum_induced_edges_mul_choose G k
      _ = ∑ _s ∈ B, k.choose 2 * G.edgeSet.ncard := by simp [B]
  obtain ⟨s, hs, hle⟩ := Finset.exists_le_of_sum_le hB (le_of_eq hsum)
  exact ⟨s, (Finset.mem_powersetCard.mp hs).2, hle⟩

/-- The averaging bound in the familiar cross-multiplied form:
`n(n-1) e(S) ≤ |E(G)| k(k-1)`. -/
theorem exists_induced_edges_le_expected (G : SimpleGraph V) {k : ℕ}
    (hk : k ≤ Fintype.card V) :
    ∃ s : Finset V, s.card = k ∧
      (Fintype.card V) * (Fintype.card V - 1) *
          (G.induce (s : Set V)).edgeSet.ncard ≤
        G.edgeSet.ncard * k * (k - 1) := by
  obtain ⟨s, hs, havg⟩ := exists_induced_edges_le_average G hk
  refine ⟨s, hs, ?_⟩
  calc
    (Fintype.card V) * (Fintype.card V - 1) * (G.induce (s : Set V)).edgeSet.ncard =
        2 * ((Fintype.card V).choose 2 * (G.induce (s : Set V)).edgeSet.ncard) := by
          rw [← two_mul_choose_two (Fintype.card V)]
          ring
    _ ≤ 2 * (k.choose 2 * G.edgeSet.ncard) := Nat.mul_le_mul_left 2 havg
    _ = G.edgeSet.ncard * (2 * k.choose 2) := by ring
    _ = _ := by rw [two_mul_choose_two]; ring


/-- A half-sized vertex set contains at most one quarter of all vertex pairs. -/
theorem four_mul_choose_two_le {n k : ℕ} (hk : 2 * k ≤ n) :
    4 * k.choose 2 ≤ n.choose 2 := by
  by_cases hk0 : k = 0
  · simp [hk0]
  · have hpred : 2 * (k - 1) ≤ n - 1 := by omega
    have hprod : (2 * k) * (2 * (k - 1)) ≤ n * (n - 1) :=
      Nat.mul_le_mul hk hpred
    have hck := two_mul_choose_two k
    have hcn := two_mul_choose_two n
    nlinarith

/-- Every feasible set size at most half the vertices has an induced graph
with at most one quarter of the edges of the original graph. -/
theorem exists_induced_edges_le_quarter (G : SimpleGraph V) {k : ℕ}
    (hk : 2 * k ≤ Fintype.card V) :
    ∃ s : Finset V, s.card = k ∧
      4 * (G.induce (s : Set V)).edgeSet.ncard ≤ G.edgeSet.ncard := by
  classical
  obtain ⟨s, hs, havg⟩ := exists_induced_edges_le_average G (k := k) (by omega)
  refine ⟨s, hs, ?_⟩
  by_cases hn : 2 ≤ Fintype.card V
  · have hpos : 0 < (Fintype.card V).choose 2 := Nat.choose_pos hn
    have hquarter := four_mul_choose_two_le hk
    apply Nat.le_of_mul_le_mul_left ?_ hpos
    calc
      (Fintype.card V).choose 2 * (4 * (G.induce (s : Set V)).edgeSet.ncard) =
          4 * ((Fintype.card V).choose 2 * (G.induce (s : Set V)).edgeSet.ncard) := by ring
      _ ≤ 4 * (k.choose 2 * G.edgeSet.ncard) := Nat.mul_le_mul_left 4 havg
      _ = (4 * k.choose 2) * G.edgeSet.ncard := by ring
      _ ≤ (Fintype.card V).choose 2 * G.edgeSet.ncard :=
        Nat.mul_le_mul_right _ hquarter
  · have hs_small : s.card < 2 := by omega
    rw [induced_edges_eq_zero_of_card_lt_two G s hs_small]
    simp

/-- For every finite graph, some set of exactly `⌊n/2⌋` vertices induces at most
one quarter of its edges. -/
theorem exists_floor_half_edges_le_quarter (G : SimpleGraph V) :
    ∃ S : Set V, S.ncard = Fintype.card V / 2 ∧
      4 * (G.induce S).edgeSet.ncard ≤ G.edgeSet.ncard := by
  classical
  obtain ⟨s, hs, hq⟩ :=
    exists_induced_edges_le_quarter G (k := Fintype.card V / 2) (by omega)
  exact ⟨(s : Set V), by simpa using hs, hq⟩

/-- If `25 |E(G)| ≤ 2 n²`, then a set of exactly `⌊n/2⌋` vertices induces at most
`n²/50` edges (expressed without division). -/
theorem exists_sparse_floor_half (G : SimpleGraph V)
    (hdensity : 25 * G.edgeSet.ncard ≤ 2 * (Fintype.card V)^2) :
    ∃ S : Set V, S.ncard = Fintype.card V / 2 ∧
      50 * (G.induce S).edgeSet.ncard ≤ (Fintype.card V)^2 := by
  obtain ⟨S, hS, hq⟩ := exists_floor_half_edges_le_quarter G
  refine ⟨S, hS, ?_⟩
  nlinarith

/-- Under the same density condition, the floor-half dense-subgraph hypothesis
from the problem statement is false, including for empty and singleton graphs. -/
theorem not_floor_half_dense_of_low_density (G : SimpleGraph V)
    (hdensity : 25 * G.edgeSet.ncard ≤ 2 * (Fintype.card V)^2) :
    ¬ (∀ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce S).edgeSet.ncard > (Fintype.card V)^2) := by
  obtain ⟨S, hS, hsparse⟩ := exists_sparse_floor_half G hdensity
  intro hdense
  have hsize : 2 * S.ncard + 1 ≥ Fintype.card V := by rw [hS]; omega
  have h := hdense S hsize
  omega

/-- Consequently, the floor-half hypothesis forces strictly more than `2 n²/25`
edges overall. -/
theorem edge_density_gt_of_floor_half_dense (G : SimpleGraph V)
    (hdense : ∀ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce S).edgeSet.ncard > (Fintype.card V)^2) :
    2 * (Fintype.card V)^2 < 25 * G.edgeSet.ncard := by
  by_contra h
  exact not_floor_half_dense_of_low_density G (by omega) hdense


#print axioms sum_induced_edges
#print axioms sum_induced_edges_mul_pairs
#print axioms exists_induced_edges_le_average
#print axioms exists_induced_edges_le_expected
#print axioms exists_induced_edges_le_quarter
#print axioms exists_floor_half_edges_le_quarter
#print axioms exists_sparse_floor_half
#print axioms not_floor_half_dense_of_low_density
#print axioms edge_density_gt_of_floor_half_dense

end Erdos128LowDensity
