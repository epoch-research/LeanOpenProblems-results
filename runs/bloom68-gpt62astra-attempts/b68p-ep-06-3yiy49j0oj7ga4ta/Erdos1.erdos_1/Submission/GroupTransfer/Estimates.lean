import Mathlib

/-! # Explicit dyadic padding length, without any uniform-in-dimension limit -/
namespace Erdos1.GroupTransfer

/-- Elementary one-sided inequality, useful when `k*x` is small. -/
private theorem inflation_guard (x : ℝ) (hx : 0 ≤ x) (k : ℕ) :
    (1+x)^k * (1 - (k:ℝ)*x) ≤ 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ, mul_assoc]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) ih
    nlinarith only [mul_nonneg (show 0 ≤ (k : ℝ) + 1 by positivity) (sq_nonneg x)]

/-- Any `2^r > k*m*(1+η)/η` suffices, including when the seed dimension varies. -/
theorem overhead_lt (m k r : ℕ) (η : ℝ) (hη : 0 < η)
    (hr : (k:ℝ)*m*(1+η)/η < 2^r) :
    (1 + (m:ℝ)/2^r)^k < 1+η := by
  let x := (m : ℝ)/2^r
  have hQ : (0:ℝ) < 2^r := by positivity
  have hs : (k:ℝ)*x*(1+η) < η := by
    dsimp only [x]
    rw [show (k:ℝ)*(m/2^r)*(1+η) = (k*m*(1+η))/2^r by ring, div_lt_iff₀ hQ]
    simpa [mul_comm] using (div_lt_iff₀ hη).mp hr
  have hg : 1 < (1+η)*(1-(k:ℝ)*x) := by linarith [show (1+η)*(1-(k:ℝ)*x) = 1+η-(k:ℝ)*x*(1+η) by ring]
  have hp : 0 < 1-(k:ℝ)*x := pos_of_mul_pos_right (lt_trans zero_lt_one hg) (by positivity)
  by_contra! h
  have hu := inflation_guard x (by dsimp [x]; positivity) k
  exact (not_lt_of_ge hu) (lt_of_lt_of_le hg (mul_le_mul_of_nonneg_right h hp.le))

/-- The cost bound in integer units translates to the claimed normalized ratio exactly. -/
theorem ceiling_ratio (I m k r : ℕ) :
    (↑(I*(2^r+m)^k) : ℝ)/2^(m+k*r) = (I:ℝ)/2^m * (1+(m:ℝ)/2^r)^k := by
  push_cast
  rw [pow_add, Nat.mul_comm k r, pow_mul,
    show (1+(m:ℝ)/2^r) = ((2:ℝ)^r+m)/2^r by field_simp, div_pow]
  ring

end Erdos1.GroupTransfer
