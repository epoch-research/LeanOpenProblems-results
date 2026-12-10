import Submission.Trident.Fan
import Submission.Trident.ReserveA

/-!
# Degree moments and ordered common-neighbor counts

All sums are in an ordinary host (no passage to a double cover). The diagonal of the
common-neighbor matrix is counted in the degree moment, but not in `Trident.excess`.
-/

namespace Trident.Trim
open SimpleGraph Finset

variable {V : Type*} [Fintype V]

open Classical in
/-- The unnormalized second moment of the degrees. -/
noncomputable def degreeMoment (G : SimpleGraph V) : ℕ := ∑ v, (G.degree v)^2

open Classical in
/-- Double-count ordered pairs satisfying any predicate, with one distinguished common neighbor. -/
theorem sum_master_pairs (G : SimpleGraph V) (R : V → V → Prop) :
    (∑ z, (Reserve.relPairs R (G.neighborFinset z) (G.neighborFinset z)).card) =
      ∑ xy ∈ Reserve.relPairs R univ univ, w G xy.1 xy.2 := by
  classical
  have hm (z : V) : Reserve.relPairs R (G.neighborFinset z) (G.neighborFinset z) =
      (Reserve.relPairs R univ univ).filter (fun xy => G.Adj xy.1 z ∧ G.Adj xy.2 z) := by
    ext ⟨x,y⟩
    simp [Reserve.relPairs, G.adj_comm z]
    tauto
  simp only [hm, w, cn, card_filter]
  exact sum_comm

open Classical in
theorem degreeMoment_eq_sum_w (G : SimpleGraph V) :
    degreeMoment G = ∑ x, ∑ y, w G x y := by
  classical
  simpa [Reserve.relPairs, degreeMoment, pow_two, Fintype.sum_prod_type] using
    sum_master_pairs G (fun _ _ => True)

open Classical in
theorem sum_neighbors_degree (G : SimpleGraph V) :
    (∑ x, ∑ u ∈ G.neighborFinset x, G.degree u) = degreeMoment G := by
  classical
  simp_rw [G.neighborFinset_eq_filter, sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro u _
  simp_rw [G.adj_comm _ u, ← sum_filter]
  simp [← G.neighborFinset_eq_filter, pow_two]

open Classical in
theorem w_le_degree (G : SimpleGraph V) (x y : V) : w G x y ≤ G.degree x := by
  classical
  apply card_le_card (t := G.neighborFinset x)
  intro z hz
  exact (G.mem_neighborFinset ..).mpr (mem_cn.mp hz).1

open Classical in
theorem w_self (G : SimpleGraph V) (x : V) : w G x x = G.degree x := by
  classical
  rw [w, show cn G x x = G.neighborFinset x by ext; simp, card_neighborFinset_eq_degree]

open Classical in
/-- Keep the diagonal cost separate, so the leading constant on `k` is exactly one. -/
theorem degreeMoment_le_excess (G : SimpleGraph V) (k : ℕ) :
    degreeMoment G ≤ k * Fintype.card V ^ 2 + excess k G + 2 * G.edgeFinset.card := by
  classical
  rw [degreeMoment_eq_sum_w, ← G.sum_degrees_eq_twice_card_edges, excess]
  have hxy (x y : V) : w G x y ≤ k + (if x = y then 0 else w G x y - k) +
      (if x = y then G.degree x else 0) := by
    by_cases h : x = y
    · subst y; simp [w_self]
    · simp [h]; omega
  apply (sum_le_sum (fun x _ => sum_le_sum (fun y _ => hxy x y))).trans_eq
  simp [sum_add_distrib, pow_two, mul_comm, mul_left_comm]

open Classical in
/-- Cauchy in integer form; valid also on the empty host. -/
theorem twice_edges_sq_le (G : SimpleGraph V) :
    (2 * G.edgeFinset.card)^2 ≤ Fintype.card V * degreeMoment G := by
  classical
  rw [← G.sum_degrees_eq_twice_card_edges, degreeMoment, ← card_univ]
  exact sq_sum_le_card_mul_sum_sq

end Trident.Trim
