import Submission.GPY.CollisionProduct

/-!
# Controlling powers of collision weights

Raising a collision weight to any fixed natural power can be absorbed into a
new natural coefficient in the prime factors: `(1 + C/p)^n ≤ 1 + A/p`,
with `A = (1+C)^n`.  This prepares an elementary squarefree-divisor expansion.
-/

open Finset
open scoped BigOperators

namespace GPY.CollisionPowers

open GPY.SingularCollision GPY.SingularSecondMoment

/-- An integer representative for the local collision constant. -/
def localNatConstant (k : ℕ) : ℕ := 2 ^ k * k

theorem cast_localNatConstant (k : ℕ) : (localNatConstant k : ℝ) = localConstant k := by
  simp [localNatConstant, localConstant]

/-- Convexity on a unit interval in elementary algebraic form. -/
theorem one_add_mul_pow_le (c u : ℝ) (hc : 0 ≤ c) (hu : 0 ≤ u) (hu1 : u ≤ 1)
    (n : ℕ) : (1 + c * u) ^ n ≤ 1 + ((1 + c) ^ n - 1) * u := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hbase : 0 ≤ 1 + c * u := by positivity
    have hp : 1 ≤ (1 + c) ^ n := one_le_pow₀ (by linarith)
    have hu2 : u ^ 2 ≤ u := by nlinarith
    have herr : 0 ≤ (((1 + c) ^ n - 1) * c) * (u - u ^ 2) :=
      mul_nonneg (mul_nonneg (by linarith) hc) (by linarith)
    calc
      _ = (1 + c * u) ^ n * (1 + c * u) := by rw [pow_succ]
      _ ≤ (1 + ((1 + c) ^ n - 1) * u) * (1 + c * u) :=
        mul_le_mul_of_nonneg_right ih hbase
      _ ≤ 1 + (((1 + c) ^ n * (1 + c)) - 1) * u := by nlinarith
      _ = _ := by rw [pow_succ]

/-- The natural coefficient which absorbs an `n`th power. -/
def powerConstant (k n : ℕ) : ℕ := (1 + localNatConstant k) ^ n

/-- A single local factor raised to a power has a linear `1/p` bound. -/
theorem local_factor_pow_le (k n p : ℕ) (hp : 1 ≤ p) :
    (1 + localConstant k / (p : ℝ)) ^ n ≤
      1 + (powerConstant k n : ℝ) / (p : ℝ) := by
  let c := localConstant k
  let u : ℝ := 1 / (p : ℝ)
  have hpR : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hpp : (0 : ℝ) < p := by linarith
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hu1 : u ≤ 1 := by
    dsimp [u]
    exact (div_le_one hpp).2 hpR
  have h := one_add_mul_pow_le c u (localConstant_nonneg k) hu hu1 n
  have hC : ((powerConstant k n : ℕ) : ℝ) = (1 + c) ^ n := by
    simp [powerConstant, cast_localNatConstant, c]
  have hsub : ((1 + c) ^ n - 1) * u ≤ (powerConstant k n : ℝ) * u := by
    rw [hC]
    nlinarith
  calc
    _ = (1 + c * u) ^ n := by dsimp [c, u]; rw [mul_one_div]
    _ ≤ 1 + ((1 + c) ^ n - 1) * u := h
    _ ≤ 1 + (powerConstant k n : ℝ) * u := by linarith
    _ = _ := by dsimp [u]; rw [mul_one_div]

/-- A power of the distance weight is controlled by a prime product with a
new natural coefficient. -/
theorem gapWeight_pow_le (k n Y d : ℕ) :
    gapWeight k Y d ^ n ≤
      ∏ p ∈ d.primeFactors.filter (fun p => Y ≤ p),
        (1 + (powerConstant k n : ℝ) / (p : ℝ)) := by
  classical
  unfold gapWeight
  rw [← Finset.prod_pow]
  apply Finset.prod_le_prod
  · intro p hp
    have h := div_nonneg (localConstant_nonneg k) (Nat.cast_nonneg p)
    exact pow_nonneg (by linarith) n
  · intro p hp
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
    exact local_factor_pow_le k n p hprime.one_le

#print axioms one_add_mul_pow_le
#print axioms local_factor_pow_le
#print axioms gapWeight_pow_le

end GPY.CollisionPowers
