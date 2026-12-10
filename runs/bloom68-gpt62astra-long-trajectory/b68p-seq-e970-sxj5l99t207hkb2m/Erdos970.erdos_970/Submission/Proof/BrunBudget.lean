import Submission.Proof.BrunDefs

/-! # Combinatorial budget for the finite Brun sieve -/

namespace Erdos970.Research.Brun

open Finset

/-- The prime products of the retained subsets are distinct integers in `[1, z ^ u]`. -/
theorem cut_card_le {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) {z : ℕ} (hz : 1 ≤ z)
    (hsize : ∀ p ∈ P, p ≤ z) (u : ℕ) : (cut P u).card ≤ z ^ u := by
  have hsub {A : Finset ℕ} (hA : A ∈ cut P u) : A ⊆ P :=
    mem_powerset.mp (mem_filter.mp hA).1
  have hfac {A : Finset ℕ} (hA : A ∈ cut P u) : (denom A).primeFactors = A :=
    Nat.primeFactors_prod fun p hp => hP p (hsub hA hp)
  calc
    (cut P u).card ≤ (Icc 1 (z ^ u)).card := by
      apply card_le_card_of_injOn denom
      · intro A hA
        apply mem_Icc.mpr
        constructor
        · exact prod_pos fun p hp => (hP p (hsub hA hp)).pos
        · calc
            denom A ≤ z ^ A.card := prod_le_pow_card A id z fun p hp => hsize p (hsub hA hp)
            _ ≤ z ^ u := Nat.pow_le_pow_right hz (mem_filter.mp hA).2
      · intro A hA B hB heq
        exact (hfac hA).symm.trans ((congrArg Nat.primeFactors heq).trans (hfac hB))
    _ = z ^ u := by simp

private theorem sum_two_pow_le (J : ℕ) : (∑ j ∈ range (J + 1), 2 ^ j) ≤ 2 * 2 ^ J := by
  induction J with
  | zero => decide
  | succ J ih =>
    rw [sum_range_succ, pow_succ (2 : ℕ) J]
    omega

/-- Raising the top index adds one copy of each old weight and a new top term. -/
private theorem weighted_two_pow_le (J : ℕ) :
    (∑ j ∈ range (J + 1), 2 ^ j * (J - j + 1)) ≤ 4 * 2 ^ J := by
  induction J with
  | zero => decide
  | succ J ih =>
    have hstep : (∑ j ∈ range (J + 1), 2 ^ j * (J + 1 - j + 1)) =
        (∑ j ∈ range (J + 1), 2 ^ j * (J - j + 1)) + ∑ j ∈ range (J + 1), 2 ^ j := by
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro j hj
      have hj' := mem_range.mp hj
      rw [show J + 1 - j + 1 = (J - j + 1) + 1 by omega, Nat.mul_add, Nat.mul_one]
    rw [sum_range_succ, hstep, Nat.sub_self, Nat.zero_add, Nat.mul_one, pow_succ (2 : ℕ) J]
    have hgeom := sum_two_pow_le J
    omega

/-- The product of all block budgets fits in a fixed power of the last scale. -/
theorem budget_product (J : ℕ) :
    (∏ j ∈ range (J + 1), (scale j) ^ (2 * (258 * (J - j + 1)) + 1)) ≤ (scale J) ^ 2066 := by
  simp only [scale, ← pow_mul, prod_pow_eq_pow_sum]
  apply Nat.pow_le_pow_right (by decide : 0 < 2)
  calc
    (∑ j ∈ range (J + 1), 2 ^ j * (2 * (258 * (J - j + 1)) + 1)) =
        516 * (∑ j ∈ range (J + 1), 2 ^ j * (J - j + 1)) + ∑ j ∈ range (J + 1), 2 ^ j := by
      rw [mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun j _ => by ring
    _ ≤ 516 * (4 * 2 ^ J) + 2 * 2 ^ J :=
      Nat.add_le_add (Nat.mul_le_mul_left 516 (weighted_two_pow_le J)) (sum_two_pow_le J)
    _ = 2 ^ J * 2066 := by ring

/-- The first scale to reach the target is at most its square. -/
theorem exists_scale_for_budget {k : ℕ} (hk : 0 < k) :
    ∃ J : ℕ, 8 * (k + 1) ^ 2 ≤ scale J ∧ scale J ≤ (8 * (k + 1) ^ 2) ^ 2 := by
  let B := 8 * (k + 1) ^ 2
  have hex : ∃ j : ℕ, B ≤ scale j :=
    ⟨B, B.lt_two_pow_self.le.trans (2 ^ B : ℕ).lt_two_pow_self.le⟩
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  cases hJ : Nat.find hex with
  | zero =>
    have h := Nat.find_spec hex
    rw [hJ] at h
    change 8 * (k + 1) ^ 2 ≤ 2 at h
    have hpos : 0 < (k + 1) ^ 2 := pow_pos (Nat.lt_succ_of_lt hk) 2
    omega
  | succ j =>
    have hj : j < Nat.find hex := (Nat.lt_succ_self j).trans_eq hJ.symm
    have hprev : scale j < B := lt_of_not_ge (Nat.find_min hex hj)
    calc
      scale (j + 1) = (scale j) ^ 2 := by simp only [scale, pow_succ (2 : ℕ) j, pow_mul]
      _ ≤ B ^ 2 := Nat.pow_le_pow_left hprev.le 2

end Erdos970.Research.Brun
