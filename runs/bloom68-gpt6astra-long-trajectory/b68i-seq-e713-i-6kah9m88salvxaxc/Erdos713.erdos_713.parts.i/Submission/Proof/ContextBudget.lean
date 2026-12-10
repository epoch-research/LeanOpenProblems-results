import Submission.Proof.ContextComponentBound
import Submission.Proof.ContextHCharge

/-! Actual root-pair budgets. The error is charged once over ALL root pairs. -/

open Finset
open scoped BigOperators

namespace ActualContext

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (J H : SimpleGraph V) [DecidableRel J.Adj] [DecidableRel H.Adj]

/-- Local rank zero forces all ORIGINAL graph edges to be absent. -/
theorem edge_count_eq_zero_of_rank_zero (hr : RankBound J H 0) : J.edgeFinset.card = 0 := by
  have hd (x : V) : J.degree x = 0 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_zero]
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro y hy
    have hxy := (SimpleGraph.mem_neighborFinset _ _ _).mp hy
    have hc := hr x (cell J H x y) ((mem_parts _ _ _ _).mpr ⟨y, hxy, rfl⟩)
    have hp : 0 < (cell J H x y).card := Finset.card_pos.mpr ⟨y, cell_self hxy⟩
    omega
  have hs := J.sum_degrees_eq_twice_card_edges
  simp only [hd, Finset.sum_const_zero] at hs
  omega

theorem sum_off_diagonal :
    (∑ u : V, ∑ v : V, if u ≠ v then (1 : ℕ) else 0) =
      Fintype.card V * (Fintype.card V - 1) := by
  have ht (u : V) : (∑ v : V, if u ≠ v then (1 : ℕ) else 0) = Fintype.card V - 1 := by
    rw [Finset.sum_boole]
    have he : (univ.filter fun v => u ≠ v) = univ.erase u := by ext; simp [ne_comm]
    simp [he]
  simp_rw [ht]
  simp

section Ordered
variable [LinearOrder V]

/-- Three disjoint kinds of error: non-H distinct roots, H-roots, and diagonals.
The first counts unordered opposite pairs, and so has total charge 4L. -/
def pairError (u v : V) : ℕ :=
  (if u ≠ v ∧ ¬ H.Adj u v then m J H u v else 0) +
  (if H.Adj u v then codeg J u v else 0) +
  (if u = v then J.degree u else 0)

theorem k_pointwise_budget (h : LocallyClustered J H) (u v : V) :
    k J H u v ≤ (if u ≠ v then 1 else 0) + pairError J H u v := by
  by_cases huv : u = v
  · subst v
    simpa [pairError] using k_diag_le_degree J H h u
  · by_cases hh : H.Adj u v
    · have hc := k_le_codeg J H h u v
      simp only [pairError, huv, hh, not_true_eq_false,
        and_false, if_false, if_true, zero_add, add_zero]
      omega
    · simpa [pairError, huv, hh] using k_le_one_add_m J H h u v

/-- Exact global error decomposition before the rank estimate. -/
theorem pairError_sum : (∑ u : V, ∑ v : V, pairError J H u v) =
    4 * lightCount J H + orderedHCharge J H + 2 * J.edgeFinset.card := by
  simp only [pairError, Finset.sum_add_distrib]
  rw [ordered_light_charge]
  have hd : (∑ u : V, ∑ v : V, if u = v then J.degree u else 0) = 2 * J.edgeFinset.card := by
    simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
    exact J.sum_degrees_eq_twice_card_edges
  rw [hd]
  rfl

/-- All H-pair and diagonal errors together cost at most 2Re, even at R=0. -/
theorem pairError_sum_bound {R : ℕ} (hr : RankBound J H R) :
    (∑ u : V, ∑ v : V, pairError J H u v) ≤
      4 * lightCount J H + 2 * R * J.edgeFinset.card := by
  rw [pairError_sum]
  have hh := orderedHCharge_bound J H hr
  by_cases hR : R = 0
  · subst R
    have he := edge_count_eq_zero_of_rank_zero J H hr
    simp only [he, mul_zero] at hh ⊢
    omega
  · have heq : R - 1 + 1 = R := by omega
    have hmul : 2 * (R - 1) * J.edgeFinset.card + 2 * J.edgeFinset.card =
        2 * R * J.edgeFinset.card := by
      calc
        _ = 2 * (R - 1 + 1) * J.edgeFinset.card := by ring
        _ = _ := by rw [heq]
    omega

theorem Q_budget_ordered (h : LocallyClustered J H) {R : ℕ} (hr : RankBound J H R) :
    Q J H ≤ Fintype.card V * (Fintype.card V - 1) +
      4 * lightCount J H + 2 * R * J.edgeFinset.card := by
  rw [Q_eq_sum_k]
  calc
    _ ≤ ∑ u : V, ∑ v : V, ((if u ≠ v then 1 else 0) + pairError J H u v) :=
      Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => k_pointwise_budget J H h u v
    _ = Fintype.card V * (Fintype.card V - 1) + ∑ u : V, ∑ v : V, pairError J H u v := by
      simp only [Finset.sum_add_distrib, sum_off_diagonal]
    _ ≤ _ := by have hb := pairError_sum_bound J H hr; omega

end Ordered

/-- Finite actual-graph pair budget, with no ordering assumption on V and no
auxiliary-degree, H-distance, positive minimum-degree, or rank-positivity premise.
The arbitrary order is used only to prove ordinary square symmetries. -/
theorem Q_budget (h : LocallyClustered J H) {R : ℕ} (hr : RankBound J H R) :
    Q J H ≤ Fintype.card V * (Fintype.card V - 1) +
      4 * lightCount J H + 2 * R * J.edgeFinset.card := by
  let : LinearOrder V := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  exact Q_budget_ordered J H h hr

/-- Real budget with the exact finite correction n(n-1). -/
theorem Q_budget_real (h : LocallyClustered J H) {R : ℕ} (hr : RankBound J H R) :
    (Q J H : ℝ) ≤ (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) +
      4 * (lightCount J H : ℝ) + 2 * R * (J.edgeFinset.card : ℝ) := by
  have hcast : (↑(Fintype.card V * (Fintype.card V - 1)) : ℝ) =
      (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) := by
    by_cases hv : Fintype.card V = 0
    · simp [hv]
    · rw [Nat.cast_mul, Nat.cast_sub (by omega)]
      simp
  have hb := Q_budget J H h hr
  have hb' : (Q J H : ℝ) ≤ ↑(Fintype.card V * (Fintype.card V - 1)) +
      4 * (lightCount J H : ℝ) + 2 * R * (J.edgeFinset.card : ℝ) := by exact_mod_cast hb
  simpa only [hcast] using hb'

end ActualContext
