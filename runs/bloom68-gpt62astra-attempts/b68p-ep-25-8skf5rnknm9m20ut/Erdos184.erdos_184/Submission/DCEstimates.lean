import Submission.Interfaces

/-! Integral power estimates for the ordered-pair count. -/
namespace EG184.DC
open Finset

set_option exponentiation.threshold 512 in
/-- The total squared degree pays both for the desired group size in every
sample and for the bad-pair count. All inequalities are over `ℕ`. -/
theorem choiceRoom {U Y : Finset ℕ} {F : ℕ → Finset ℕ} {t : ℕ} (ht : 10000 ≤ t)
    (hu : t^100 ≤ 24 * U.card) (hu' : U.card ≤ t^101) (hy : Y.card ≤ t^101)
    (hd : ∀ x ∈ U, t^98 ≤ 2 * (F x).card) :
    Y.card^2 * t^92 + U.card^2 * (t^40)^2 < ∑ x ∈ U, (F x).card^2 := by
  have hY : Y.card^2 * t^92 ≤ t^294 := calc
    _ ≤ (t^101)^2 * t^92 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hy 2)
    _ = _ := by rw [← Nat.pow_mul, ← Nat.pow_add]
  have hB : U.card^2 * (t^40)^2 ≤ t^294 := calc
    _ ≤ (t^101)^2 * (t^40)^2 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hu' 2)
    _ = t^282 := by rw [← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide)
  have hloc (x) (hx : x ∈ U) : t^196 ≤ 4 * (F x).card^2 := calc
    _ = (t^98)^2 := Nat.pow_mul t 98 2
    _ ≤ (2 * (F x).card)^2 := Nat.pow_le_pow_left (hd x hx) 2
    _ = _ := Nat.mul_pow ..
  have hsum : U.card * t^196 ≤ 4 * ∑ x ∈ U, (F x).card^2 := by
    simpa only [sum_const, nsmul_eq_mul, Nat.cast_id, ← mul_sum] using sum_le_sum hloc
  have htot : t^296 ≤ 96 * ∑ x ∈ U, (F x).card^2 := calc
    _ = t^100 * t^196 := Nat.pow_add t 100 196
    _ ≤ (24 * U.card) * t^196 := Nat.mul_le_mul_right _ hu
    _ = 24 * (U.card * t^196) := Nat.mul_assoc ..
    _ ≤ 24 * (4 * ∑ x ∈ U, (F x).card^2) := Nat.mul_le_mul_left 24 hsum
    _ = _ := (Nat.mul_assoc 24 4 _).symm
  have hgap : 192 * t^294 < t^296 := calc
    _ < t^2 * t^294 := Nat.mul_lt_mul_of_pos_right
      (lt_of_lt_of_le (by decide : 192 < 10000^2) (Nat.pow_le_pow_left ht 2))
      (pow_pos (by omega) _)
    _ = _ := (Nat.pow_add t 2 294).symm
  omega

end EG184.DC
