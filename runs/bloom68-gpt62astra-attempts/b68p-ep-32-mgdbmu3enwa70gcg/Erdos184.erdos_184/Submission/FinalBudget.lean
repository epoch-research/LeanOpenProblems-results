import Submission.LocalDefs

/-!
# Final budgets at the hundredth-root scale

All parameters are implicit natural numbers. In `Weighted184.FinalBudget`,
* `routing_budget hk hlo hhi` gives the strict routing bound and the diameter bound;
* `packing_budget hk hlo hhi hm hq` bounds the total packing cost;
* `bad_counts hk hlo hlog ha hz` bounds each of the two exceptional counts.

Here `hk : 16 ≤ k`, `hlo : k ^ 100 ≤ b`, and `hhi : b ≤ 2 * k ^ 100`.
-/

namespace Weighted184.FinalBudget

/-- The routing error fits strictly below `k ^ 80`, while `16 * k ^ 20`
steps suffice for the diameter inequality. -/
theorem routing_budget {k b : ℕ} (hk : 16 ≤ k) (_hlo : k ^ 100 ≤ b) (hhi : b ≤ 2 * k ^ 100) :
    2 * (2 * k ^ 60 + k ^ 50 + k ^ 110 * (16 * k ^ 20) / k ^ 60 +
      (3 + 16 * k ^ 20) * k ^ 10) < k ^ 80 ∧
    6 * b ≤ k ^ 80 * (16 * k ^ 20) := by
  have hk₀ : 0 < k := by omega
  constructor
  · have hdiv : k ^ 110 * (16 * k ^ 20) / k ^ 60 = 16 * k ^ 70 := by
      rw [show k ^ 110 * (16 * k ^ 20) = (16 * k ^ 70) * k ^ 60 by ring,
        Nat.mul_div_cancel _ (pow_pos hk₀ _)]
    have small (i : ℕ) (hi : i ≤ 70) : k ^ i ≤ k ^ 70 := Nat.pow_le_pow_right hk₀ hi
    calc
      _ = 2 * (2 * k ^ 60 + k ^ 50 + 16 * k ^ 70 + 3 * k ^ 10 + 16 * k ^ 30) := by
        rw [hdiv]; ring
      _ ≤ 76 * k ^ 70 := by
        have := small 60 (by decide)
        have := small 50 (by decide)
        have := small 10 (by decide)
        have := small 30 (by decide)
        omega
      _ < k ^ 10 * k ^ 70 := Nat.mul_lt_mul_of_pos_right
        ((by decide : 76 < 16 ^ 10).trans_le (Nat.pow_le_pow_left hk 10)) (pow_pos hk₀ _)
      _ = k ^ 80 := (pow_add k 10 70).symm
  · calc
      6 * b ≤ 6 * (2 * k ^ 100) := Nat.mul_le_mul_left _ hhi
      _ ≤ 16 * k ^ 100 := by omega
      _ = k ^ 80 * (16 * k ^ 20) := by ring

/-- The quadratic term and the divided edge count each cost at most `b`. -/
theorem packing_budget {k b m q : ℕ} (hk : 16 ≤ k) (hlo : k ^ 100 ≤ b) (hhi : b ≤ 2 * k ^ 100)
    (hm : m ≤ k ^ 110) (hq : q * k ^ 80 ≤ b) :
    12 * (b + q ^ 2 * (k ^ 50 + 1) + m / k ^ 10) ≤ 36 * b := by
  have hk₀ : 0 < k := by omega
  have hq' : q ≤ 2 * k ^ 20 := by
    apply Nat.le_of_mul_le_mul_right (c := k ^ 80) _ (pow_pos hk₀ _)
    calc
      q * k ^ 80 ≤ 2 * k ^ 100 := hq.trans hhi
      _ = (2 * k ^ 20) * k ^ 80 := by ring
  have hper : q * (k ^ 50 + 1) ≤ k ^ 80 := calc
    _ ≤ (2 * k ^ 20) * (2 * k ^ 50) := Nat.mul_le_mul hq' (by
      have := Nat.one_le_pow 50 k hk₀
      omega)
    _ = 4 * k ^ 70 := by ring
    _ ≤ k ^ 10 * k ^ 70 := Nat.mul_le_mul_right _
      ((by decide : 4 ≤ 16 ^ 10).trans (Nat.pow_le_pow_left hk 10))
    _ = k ^ 80 := (pow_add k 10 70).symm
  have hquad : q ^ 2 * (k ^ 50 + 1) ≤ b := calc
    _ = q * (q * (k ^ 50 + 1)) := by rw [pow_two, mul_assoc]
    _ ≤ q * k ^ 80 := Nat.mul_le_mul_left _ hper
    _ ≤ b := hq
  have hquot : m / k ^ 10 ≤ b := Nat.div_le_of_le_mul <| calc
    m ≤ k ^ 110 := hm
    _ = k ^ 10 * k ^ 100 := pow_add k 10 100
    _ ≤ k ^ 10 * b := Nat.mul_le_mul_left _ hlo
  omega

/-- Multiplying the bad-count bounds by `16` and cancelling the positive
scale factors loses at most `b` in each count. -/
theorem bad_counts {k b a z : ℕ} (hk : 16 ≤ k) (hlo : k ^ 100 ≤ b)
    (hlog : 32 * k ^ 80 * Nat.log 2 b ≤ k ^ 88)
    (ha : a * k ^ 88 ≤ 2 * k ^ 80 * b * Nat.log 2 b) (hz : z * k ^ 50 ≤ 2 * k ^ 110) :
    16 * a ≤ b ∧ 16 * z ≤ b := by
  have hk₀ : 0 < k := by omega
  constructor
  · apply Nat.le_of_mul_le_mul_right (c := k ^ 88) _ (pow_pos hk₀ _)
    calc
      (16 * a) * k ^ 88 = 16 * (a * k ^ 88) := Nat.mul_assoc ..
      _ ≤ 16 * (2 * k ^ 80 * b * Nat.log 2 b) := Nat.mul_le_mul_left _ ha
      _ = b * (32 * k ^ 80 * Nat.log 2 b) := by ring
      _ ≤ b * k ^ 88 := Nat.mul_le_mul_left _ hlog
  · apply Nat.le_of_mul_le_mul_right (c := k ^ 50) _ (pow_pos hk₀ _)
    calc
      (16 * z) * k ^ 50 = 16 * (z * k ^ 50) := Nat.mul_assoc ..
      _ ≤ 16 * (2 * k ^ 110) := Nat.mul_le_mul_left _ hz
      _ = 32 * k ^ 110 := by ring
      _ ≤ k ^ 40 * k ^ 110 := Nat.mul_le_mul_right _
        ((by decide : 32 ≤ 16 ^ 40).trans (Nat.pow_le_pow_left hk 40))
      _ = k ^ 100 * k ^ 50 := by ring
      _ ≤ b * k ^ 50 := Nat.mul_le_mul_right _ hlo

end Weighted184.FinalBudget
