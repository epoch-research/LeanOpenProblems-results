import Submission.BookStabDefs

/-! # Incidences used in the two-radius ball extraction

The capacity on a dart `xy` counts the neighbors of `y` in the set of
heavy partners of `x`, **including** the distinguished vertex `x`.
All distances in this file are unnormalized neighbor symmetric differences.
-/

open Finset SimpleGraph
open scoped Classical symmDiff
noncomputable section
namespace MarkStab

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Closed ball in the neighborhood distance, restricted to the ambient set `U`. -/
def twinBall (U : Finset V) (x : V) (R : ℝ) : Finset V :=
  U.filter fun u ↦ distN G x u ≤ R

namespace BallProof

/-- Heavy partners together with the center itself, regardless of its degree. -/
def mates (L : ℕ) (x : V) : Finset V :=
  univ.filter fun u ↦ u = x ∨ L ≤ Book713.codeg G x u

theorem co_comm (x u : V) : co G x u = co G u x := by
  simp only [co, Book713.codeg, Book713.common, inter_comm (G.neighborFinset x)]

theorem co_le_degree (x u : V) : co G x u ≤ degR G x := by
  apply Nat.cast_le.mpr
  rw [← G.card_neighborFinset_eq_degree x]
  exact card_le_card inter_subset_left

/-- The radius is exactly the sum of the two one-sided neighborhood deficits. -/
theorem distN_eq (x u : V) : distN G x u = degR G x + degR G u - 2 * co G x u := by
  let A := G.neighborFinset x
  let B := G.neighborFinset u
  have h : (A ∆ B).card + 2 * (A ∩ B).card = A.card + B.card := by
    rw [Finset.symmDiff_def, card_union_of_disjoint disjoint_sdiff_sdiff]
    have hA := card_sdiff_add_card_inter A B
    have hB := card_sdiff_add_card_inter B A
    rw [inter_comm B A] at hB
    omega
  have hr : ((A ∆ B).card : ℝ) + 2 * (A ∩ B).card = (A.card : ℝ) + B.card := by exact_mod_cast h
  change ((A ∆ B).card : ℝ) = (G.degree x : ℝ) + G.degree u - 2 * (A ∩ B).card
  rw [← G.card_neighborFinset_eq_degree x, ← G.card_neighborFinset_eq_degree u]
  linarith only [hr]

/-- Double count `u-y-x` with `u ∈ P`. -/
theorem sum_co (x : V) (P : Finset V) :
    (∑ u ∈ P, co G x u) = ∑ y ∈ G.neighborFinset x, ((P ∩ G.neighborFinset y).card : ℝ) := calc
  _ = ∑ u ∈ P, ∑ _y ∈ Book713.common G x u, (1:ℝ) := by simp [co, Book713.codeg]
  _ = ∑ y ∈ G.neighborFinset x, ∑ _u ∈ P ∩ G.neighborFinset y, (1:ℝ) :=
    sum_comm' (by simp [adj_comm, and_left_comm, and_comm])
  _ = _ := by simp

theorem mates_inter_eq {L : ℕ} {x y : V} (hxy : G.Adj x y) :
    mates G L x ∩ G.neighborFinset y = pocket G L x y := by
  ext u
  by_cases h : u = x
  · subst u; simp [mates, pocket, hxy.symm]
  · simp [mates, pocket, h, and_comm]

theorem pocket_card (L : ℕ) (x y : V) : ((pocket G L x y).card : ℝ) = cap G L x y := by
  have h : x ∉ Book713.fatPartners G L x y := by simp
  simp [pocket, h, cap, Book713.s, add_comm]

/-- Exact capacity identity, with no assumption on degrees or on the book parameter. -/
theorem mates_sum (L : ℕ) (x : V) :
    (∑ u ∈ mates G L x, co G x u) = ∑ y ∈ G.neighborFinset x, cap G L x y := by
  rw [sum_co]
  apply sum_congr rfl
  intro y hy
  rw [mates_inter_eq G ((G.mem_neighborFinset x y).mp hy), pocket_card]

/-- Any subset of mates has codegree sum bounded by the sum of the capacities. -/
theorem sum_co_le_caps {L : ℕ} {x : V} {U : Finset V} (hU : U ⊆ mates G L x) :
    (∑ u ∈ U, co G x u) ≤ ∑ y ∈ G.neighborFinset x, cap G L x y := by
  rw [← mates_sum]
  exact sum_le_sum_of_subset_of_nonneg hU fun _ _ _ ↦ Nat.cast_nonneg _

/-- A local weighted pigeonhole bound for a common lower codegree threshold. -/
theorem threshold_card_le_caps {L : ℕ} {x : V} {p : ℝ} {U : Finset V}
    (hL : (L : ℝ) ≤ p) (hU : ∀ u ∈ U, p ≤ co G x u) :
    U.card * p ≤ ∑ y ∈ G.neighborFinset x, cap G L x y := calc
  _ = ∑ _u ∈ U, p := by simp
  _ ≤ ∑ u ∈ U, co G x u := sum_le_sum hU
  _ ≤ _ := sum_co_le_caps G fun u hu ↦ by
    simp only [mates, mem_filter, mem_univ, true_and]
    exact Or.inr (Nat.cast_le.mp (hL.trans (hU u hu)))

end BallProof
end MarkStab
