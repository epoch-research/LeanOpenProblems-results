import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-!
# The subpower bound for the number of divisors

For `ε > 0`, put `A = max 1 (1 / (2^ε - 1))` and choose `N ≥ 2^(1/ε)`.
The local factor `v + 1` is bounded by `(p^ε)^v` at primes `p ≥ N` and by
`A * (p^ε)^v` at the remaining primes, by Bernoulli's inequality in both
cases. Thus `A^N` is a constant independent of `n`.
-/

namespace Dirty6

/-- Bernoulli's inequality absorbs a prime-power divisor count with a single
factor `K`, independent of the valuation `v`. -/
private theorem valuation_bound {a K : ℝ} (ha : 0 ≤ a) (hK : 1 ≤ K)
    (hKa : 1 ≤ K * (a - 1)) (v : ℕ) : (v : ℝ) + 1 ≤ K * a ^ v := by
  calc
    (v : ℝ) + 1 = v * (1 : ℝ) + 1 := by rw [mul_one]
    _ ≤ v * (K * (a - 1)) + K :=
      add_le_add (mul_le_mul_of_nonneg_left hKa (Nat.cast_nonneg v)) hK
    _ = K * (1 + v * (a - 1)) := by ring
    _ ≤ K * a ^ v := mul_le_mul_of_nonneg_left
      (one_add_mul_sub_le_pow (show -1 ≤ a by linarith) v) (zero_le_one.trans hK)

/-- The standard divisor bound `τ(n) ≪_ε n^ε`, uniform for all positive `n`. -/
theorem divisor_count_le_rpow {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ n : ℕ, 0 < n → (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ ε := by
  let A : ℝ := max 1 (1 / ((2 : ℝ) ^ ε - 1))
  have hA : 1 ≤ A := le_max_left ..
  have hA₂ : 1 ≤ A * ((2 : ℝ) ^ ε - 1) :=
    (div_le_iff₀ (sub_pos.mpr (Real.one_lt_rpow (by norm_num) hε))).mp (le_max_right ..)
  obtain ⟨N, hN⟩ := exists_nat_ge ((2 : ℝ) ^ ε⁻¹)
  let b (p : ℕ) : ℝ := if p < N then A else 1
  have hlocal (p v : ℕ) (hp : 2 ≤ p) : (v : ℝ) + 1 ≤ b p * ((p : ℝ) ^ ε) ^ v := by
    apply valuation_bound (Real.rpow_nonneg (Nat.cast_nonneg p) ε)
    · by_cases h : p < N <;> simp [b, h, hA]
    · by_cases h : p < N
      · rw [show b p = A by simp [b, h]]
        have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
        exact hA₂.trans (mul_le_mul_of_nonneg_left (sub_le_sub_right
          (Real.rpow_le_rpow (by norm_num) hp' hε.le) 1) (zero_le_one.trans hA))
      · have hlarge : 2 ≤ (p : ℝ) ^ ε :=
          (Real.rpow_inv_le_iff_of_pos (by norm_num) (Nat.cast_nonneg p) hε).mp
            (hN.trans (Nat.cast_le.mpr (le_of_not_gt h)))
        simp only [b, if_neg h, one_mul]
        linarith
  refine ⟨A ^ N, pow_pos (zero_lt_one.trans_le hA) _, ?_⟩
  intro n hn
  -- Only primes below the fixed cutoff cost a factor `A`.
  have hb : (∏ p ∈ n.primeFactors, b p) ≤ A ^ N := by
    change (∏ p ∈ n.primeFactors, if p < N then A else 1) ≤ _
    rw [← Finset.prod_filter (s := n.primeFactors) (· < N) (fun _ => A), Finset.prod_const]
    apply pow_le_pow_right₀ hA
    have hsub : n.primeFactors.filter (· < N) ⊆ Finset.range N :=
      fun _ hp => Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
    simpa using Finset.card_le_card hsub
  have hpow : (∏ p ∈ n.primeFactors, ((p : ℝ) ^ ε) ^ (n.factorization p)) = (n : ℝ) ^ ε := by
    simp_rw [Real.rpow_pow_comm (Nat.cast_nonneg _) ε _]
    rw [Real.finsetProd_rpow _ _ (fun p _ => pow_nonneg (Nat.cast_nonneg p) _) ε]
    exact congrArg (fun x : ℝ => x ^ ε) (by
      exact_mod_cast (Nat.prod_primeFactors_pow_factorization hn.ne').symm)
  calc
    (n.divisors.card : ℝ) = ∏ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1) := by
      rw [Nat.card_divisors hn.ne']
      simp only [Nat.cast_prod, Nat.cast_add, Nat.cast_one]
    _ ≤ ∏ p ∈ n.primeFactors, b p * ((p : ℝ) ^ ε) ^ (n.factorization p) :=
      Finset.prod_le_prod (fun _ _ => by positivity)
        (fun p hp => hlocal p _ (Nat.prime_of_mem_primeFactors hp).two_le)
    _ = (∏ p ∈ n.primeFactors, b p) * (n : ℝ) ^ ε := by rw [Finset.prod_mul_distrib, hpow]
    _ ≤ _ := mul_le_mul_of_nonneg_right hb (Real.rpow_nonneg (Nat.cast_nonneg n) ε)

end Dirty6
