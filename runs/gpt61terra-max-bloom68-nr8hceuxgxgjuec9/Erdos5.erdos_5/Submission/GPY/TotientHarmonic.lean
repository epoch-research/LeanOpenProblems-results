import Mathlib

/-!
# An elementary polylogarithmic bound for the totient ratio

The trivial progression-error bound used in GPY needs `q/φ(q)` to grow at
most polylogarithmically.  We prove the explicit elementary estimate

`q / φ(q) ≤ (1 + log q)^2` for every positive `q`.

The proof uses Euler's totient product and the fact that the sum of the
reciprocals of the divisors of `rad(q)` is bounded by the `q`th harmonic
number.  No prime number theorem or Bombieri–Vinogradov input is used.
-/

open Finset ArithmeticFunction UniqueFactorizationMonoid
open scoped BigOperators

namespace GPY.TotientHarmonic

/-- The arithmetic function `n ↦ 1/n`, with its standard value 0 at 0. -/
noncomputable def reciprocal : ArithmeticFunction ℝ :=
  ⟨fun n => (n : ℝ)⁻¹, by simp⟩

/-- Reciprocal is completely multiplicative, and hence multiplicative. -/
theorem reciprocal_multiplicative : reciprocal.IsMultiplicative := by
  rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero]
  constructor
  · simp [reciprocal]
  · intro m n hm hn hcop
    simp [reciprocal, Nat.cast_mul, mul_inv_rev, mul_comm]

/-- The finite Euler product `∏_{p|q}(1+1/p)` is at most the harmonic sum. -/
theorem prime_product_le_harmonic (q : ℕ) (hq : 0 < q) :
    (∏ p ∈ q.primeFactors, (1 + (p : ℝ)⁻¹)) ≤ (harmonic q : ℝ) := by
  classical
  have hprod := reciprocal_multiplicative.prodPrimeFactors_one_add_of_squarefree
    (squarefree_radical (a := q))
  have heq : (∏ p ∈ q.primeFactors, (1 + (p : ℝ)⁻¹)) =
      ∑ d ∈ (radical q).divisors, (d : ℝ)⁻¹ := by
    simpa [reciprocal, Nat.primeFactors_radical] using hprod
  rw [heq]
  have hsub : (radical q).divisors ⊆ Finset.Icc 1 q := by
    intro d hd
    have hdpos := Nat.pos_of_mem_divisors hd
    have hdle := Nat.divisor_le hd
    have hrle := (Nat.radical_le_self_iff).2 hq.ne'
    exact Finset.mem_Icc.mpr ⟨hdpos, hdle.trans hrle⟩
  have hsum : (∑ d ∈ (radical q).divisors, (d : ℝ)⁻¹) ≤
      ∑ d ∈ Finset.Icc 1 q, (d : ℝ)⁻¹ := by
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun d _ _ => inv_nonneg.mpr (Nat.cast_nonneg d))
  have hh : (harmonic q : ℝ) = ∑ d ∈ Finset.Icc 1 q, (d : ℝ)⁻¹ := by
    simp [harmonic_eq_sum_Icc]
  simpa [hh] using hsum

/-- The local inequality at each prime. -/
theorem prime_totient_factor_le (p : ℕ) (hp : p.Prime) :
    (1 - (p : ℝ)⁻¹)⁻¹ ≤ (1 + (p : ℝ)⁻¹) ^ 2 := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0 : ℝ) < p := by linarith
  have hpne : (p : ℝ) ≠ 0 := ne_of_gt hp0
  have hfac : 0 < 1 - (p : ℝ)⁻¹ := by
    have hi : (p : ℝ)⁻¹ ≤ (1 / 2 : ℝ) := by
      simpa using one_div_le_one_div_of_le (show (0 : ℝ) < 2 by norm_num) hp2
    linarith
  rw [← one_div]
  apply (div_le_iff₀ hfac).2
  field_simp
  nlinarith [sq_nonneg ((p : ℝ) - 2)]

/-- The Euler-product expression for `q/φ(q)`. -/
theorem totient_ratio_eq_product (q : ℕ) (hq : 0 < q) :
    (q : ℝ) / (q.totient : ℝ) =
      ∏ p ∈ q.primeFactors, (1 - (p : ℝ)⁻¹)⁻¹ := by
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hφ0 : (q.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hq).ne'
  have hφ : (q.totient : ℝ) =
      (q : ℝ) * ∏ p ∈ q.primeFactors, (1 - (p : ℝ)⁻¹) := by
    have h := congrArg (fun x : ℚ => (x : ℝ)) (Nat.totient_eq_mul_prod_factors q)
    simpa only [Rat.cast_natCast, Rat.cast_mul, Rat.cast_prod, Rat.cast_sub,
      Rat.cast_one, Rat.cast_inv] using h
  rw [Finset.prod_inv_distrib]
  rw [hφ]
  field_simp

/-- Explicit elementary polylogarithmic bound needed by the trivial error
estimate. -/
theorem totient_ratio_le_log_sq (q : ℕ) (hq : 0 < q) :
    (q : ℝ) / (q.totient : ℝ) ≤ (1 + Real.log (q : ℝ)) ^ 2 := by
  classical
  have hlocal : (∏ p ∈ q.primeFactors, (1 - (p : ℝ)⁻¹)⁻¹) ≤
      ∏ p ∈ q.primeFactors, (1 + (p : ℝ)⁻¹) ^ 2 := by
    apply Finset.prod_le_prod
    · intro p hp
      apply inv_nonneg.mpr
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      have hi : (p : ℝ)⁻¹ ≤ (1 / 2 : ℝ) := by
        simpa using one_div_le_one_div_of_le (show (0 : ℝ) < 2 by norm_num) hp2
      linarith
    · intro p hp
      exact prime_totient_factor_le p (Nat.prime_of_mem_primeFactors hp)
  have hprod_nonneg : 0 ≤ ∏ p ∈ q.primeFactors, (1 + (p : ℝ)⁻¹) := by
    apply Finset.prod_nonneg
    intro p hp
    positivity
  have hprod_le : (∏ p ∈ q.primeFactors, (1 + (p : ℝ)⁻¹)) ≤
      1 + Real.log (q : ℝ) :=
    (prime_product_le_harmonic q hq).trans (harmonic_le_one_add_log q)
  calc
    _ = ∏ p ∈ q.primeFactors, (1 - (p : ℝ)⁻¹)⁻¹ := totient_ratio_eq_product q hq
    _ ≤ ∏ p ∈ q.primeFactors, (1 + (p : ℝ)⁻¹) ^ 2 := hlocal
    _ = (∏ p ∈ q.primeFactors, (1 + (p : ℝ)⁻¹)) ^ 2 := by rw [Finset.prod_pow]
    _ ≤ _ := pow_le_pow_left₀ hprod_nonneg hprod_le 2

#print axioms reciprocal_multiplicative
#print axioms prime_product_le_harmonic
#print axioms prime_totient_factor_le
#print axioms totient_ratio_eq_product
#print axioms totient_ratio_le_log_sq

end GPY.TotientHarmonic
