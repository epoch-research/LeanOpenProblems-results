import FormalConjecturesUtil
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# An unconditional subpower bound for the number of divisors

The proof first bounds the `m`-th power of the divisor count by a constant
multiple of `n`, splitting the prime factors at `2 ^ m`. Comparing `m`-th
powers then gives a bound by any positive real power of `n`.
-/

open scoped BigOperators

namespace GrowthCriterion

/-- A uniform exponential bound for a fixed power of a successor. -/
private lemma succ_pow_le_factorial_mul_two_pow (e m : ℕ) :
    (e + 1) ^ m ≤ (m.factorial * 2 ^ m) * 2 ^ e := by
  calc
    (e + 1) ^ m ≤ (e + 1).ascFactorial m := Nat.pow_succ_le_ascFactorial _ _
    _ = m.factorial * (e + m).choose m := Nat.ascFactorial_eq_factorial_mul_choose _ _
    _ ≤ m.factorial * 2 ^ (e + m) :=
      Nat.mul_le_mul_left _ (Nat.choose_le_two_pow _ _)
    _ = (m.factorial * 2 ^ m) * 2 ^ e := by rw [pow_add]; ac_rfl

/-- The small prime factors contribute at most one fixed factor each. -/
private lemma divisor_card_pow_le (m n : ℕ) (hn : n ≠ 0) :
    n.divisors.card ^ m ≤ (m.factorial * 2 ^ m) ^ (2 ^ m) * n := by
  let K : ℕ := m.factorial * 2 ^ m
  let s := n.primeFactors.filter (fun p ↦ p < 2 ^ m)
  have hK : 0 < K := by dsimp [K]; positivity
  have hs : s.card ≤ 2 ^ m := by
    calc
      s.card ≤ (Finset.range (2 ^ m)).card := Finset.card_le_card (by
        intro p hp
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hp).2)
      _ = 2 ^ m := Finset.card_range _
  have hp_bound (p : ℕ) (hp : p ∈ n.primeFactors) :
      (n.factorization p + 1) ^ m ≤
        (if p < 2 ^ m then K else 1) * p ^ n.factorization p := by
    by_cases hsmall : p < 2 ^ m
    · rw [if_pos hsmall]
      exact (succ_pow_le_factorial_mul_two_pow _ _).trans
        (Nat.mul_le_mul_left K
          (Nat.pow_le_pow_left (Nat.prime_of_mem_primeFactors hp).two_le _))
    · rw [if_neg hsmall, one_mul]
      calc
        (n.factorization p + 1) ^ m ≤ (2 ^ n.factorization p) ^ m :=
          Nat.pow_le_pow_left (Nat.succ_le_of_lt Nat.lt_two_pow_self) _
        _ = (2 ^ m) ^ n.factorization p := by
          rw [← pow_mul, ← pow_mul, Nat.mul_comm (n.factorization p) m]
        _ ≤ p ^ n.factorization p := Nat.pow_le_pow_left (Nat.le_of_not_gt hsmall) _
  calc
    n.divisors.card ^ m = ∏ p ∈ n.primeFactors, (n.factorization p + 1) ^ m := by
      rw [Nat.card_divisors hn, Finset.prod_pow]
    _ ≤ ∏ p ∈ n.primeFactors,
        (if p < 2 ^ m then K else 1) * p ^ n.factorization p :=
      Finset.prod_le_prod' hp_bound
    _ = K ^ s.card * n := by
      rw [Finset.prod_mul_distrib, ← Finset.prod_filter, Finset.prod_const,
        ← Nat.prod_primeFactors_pow_factorization hn]
    _ ≤ (m.factorial * 2 ^ m) ^ (2 ^ m) * n :=
      Nat.mul_le_mul_right n (Nat.pow_le_pow_right hK hs)

/-- For every positive real exponent, the divisor count is bounded by a
constant multiple of that power, uniformly over all positive natural numbers. -/
theorem divisor_card_le_const_mul_rpow (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ ε := by
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
  have hmε : 1 ≤ ε * (m : ℝ) := by
    simpa only [mul_comm] using (le_of_lt ((div_lt_iff₀ hε).mp hm))
  have hm0 : m ≠ 0 := by
    rintro rfl
    norm_num at hmε
  let D : ℕ := (m.factorial * 2 ^ m) ^ (2 ^ m)
  have hDpos : 0 < D := by dsimp [D]; positivity
  have hDR : (1 : ℝ) ≤ D := by exact_mod_cast (Nat.succ_le_of_lt hDpos)
  refine ⟨(D : ℝ), by exact_mod_cast hDpos, ?_⟩
  intro n hn
  have hn0 : n ≠ 0 := by omega
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hpower : (n.divisors.card : ℝ) ^ m ≤ (D : ℝ) * n := by
    exact_mod_cast divisor_card_pow_le m n hn0
  have hn_le : (n : ℝ) ≤ ((n : ℝ) ^ ε) ^ m := by
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg n)]
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hnR hmε
  apply le_of_pow_le_pow_left₀ hm0 (by positivity)
  calc
    (n.divisors.card : ℝ) ^ m ≤ (D : ℝ) * n := hpower
    _ ≤ (D : ℝ) ^ m * ((n : ℝ) ^ ε) ^ m :=
      mul_le_mul (le_self_pow₀ hDR hm0) hn_le (Nat.cast_nonneg n)
        (pow_nonneg (Nat.cast_nonneg D) m)
    _ = ((D : ℝ) * (n : ℝ) ^ ε) ^ m := (mul_pow _ _ _).symm

end GrowthCriterion
