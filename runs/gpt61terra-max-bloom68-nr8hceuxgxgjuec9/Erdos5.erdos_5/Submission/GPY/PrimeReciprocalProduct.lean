import Submission.GPY.PrimeReciprocal

/-!
# Logarithmic bounds for products over small primes

The reciprocal-prime estimate gives a uniform polynomial bound in
`1 + log H` for products of local factors bounded by `exp(A/p)`.  This is
an elementary ingredient for bounding normalized GPY Euler products when the
shifts lie in a growing window; it contains no prime-distribution hypothesis.
-/

open Filter Set Real Complex Finset
open scoped Topology BigOperators
set_option maxHeartbeats 3000000
namespace GPY.PrimeReciprocalProduct
open GPY.ScaleBounds GPY.PrimeReciprocal

/-- A bounded exponential of the prime reciprocal sum is at most a fixed
power of `1 + log H`. -/
theorem exp_reciprocalSum_le_logScale_pow (A : ℝ) (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∃ m : ℕ, ∀ H : ℕ,
      Real.exp (A * reciprocalSum H) ≤ C * logScale H ^ m := by
  obtain ⟨B, hB, hsum⟩ := reciprocalSum_le_log_logScale
  obtain ⟨m, hm⟩ := exists_nat_ge (A * B)
  refine ⟨Real.exp (m : ℝ), Real.exp_pos _, m, ?_⟩
  intro H
  have hL : 1 ≤ logScale H := logScale_ge_one H
  have hL0 : 0 < logScale H := by linarith
  have hlog : 0 ≤ Real.log (logScale H) := Real.log_nonneg hL
  have h1 : A * reciprocalSum H ≤ A * B * (1 + Real.log (logScale H)) := by
    calc
      _ ≤ A * (B * (1 + Real.log (logScale H))) :=
        mul_le_mul_of_nonneg_left (hsum H) hA
      _ = _ := by ring
  have h2 : A * B * (1 + Real.log (logScale H)) ≤
      (m : ℝ) * (1 + Real.log (logScale H)) :=
    mul_le_mul_of_nonneg_right hm (by linarith)
  calc
    _ ≤ Real.exp ((m : ℝ) * (1 + Real.log (logScale H))) := Real.exp_le_exp.mpr (h1.trans h2)
    _ = Real.exp (m : ℝ) * logScale H ^ m := by
      rw [mul_add, mul_one, Real.exp_add, Real.exp_nat_mul, Real.exp_log hL0]

/-- The same bound applies to any finite subset of the primes up to `H`. -/
theorem exp_prime_sum_le_logScale_pow (A : ℝ) (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∃ m : ℕ, ∀ (H : ℕ) (P : Finset ℕ),
      (∀ p ∈ P, p.Prime ∧ p ≤ H) →
      Real.exp (∑ p ∈ P, A / (p : ℝ)) ≤ C * logScale H ^ m := by
  obtain ⟨C, hC, m, hbound⟩ := exp_reciprocalSum_le_logScale_pow A hA
  refine ⟨C, hC, m, ?_⟩
  intro H P hP
  let Q := (Finset.Icc 1 H).filter Nat.Prime
  have hsub : P ⊆ Q := by
    intro p hp
    obtain ⟨hpp, hpH⟩ := hP p hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpp.one_le, hpH⟩, hpp⟩
  have hsum : (∑ p ∈ P, A / (p : ℝ)) ≤ A * reciprocalSum H := by
    calc
      _ ≤ ∑ p ∈ Q, A / (p : ℝ) := Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun p hp hp' => div_nonneg hA (Nat.cast_nonneg p))
      _ = A * reciprocalSum H := by
        unfold GPY.PrimeReciprocal.reciprocalSum
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro p hp
        ring
  exact (Real.exp_le_exp.mpr hsum).trans (hbound H)

/-- Products with factors `1+A/p` obey the same logarithmic bound. -/
theorem prime_product_le_logScale_pow (A : ℝ) (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∃ m : ℕ, ∀ (H : ℕ) (P : Finset ℕ),
      (∀ p ∈ P, p.Prime ∧ p ≤ H) →
      (∏ p ∈ P, (1 + A / (p : ℝ))) ≤ C * logScale H ^ m := by
  obtain ⟨C, hC, m, hbound⟩ := exp_prime_sum_le_logScale_pow A hA
  refine ⟨C, hC, m, ?_⟩
  intro H P hP
  exact (Real.prod_one_add_le_exp_sum P (fun p => div_nonneg hA (Nat.cast_nonneg p))).trans
    (hbound H P hP)

#print axioms exp_reciprocalSum_le_logScale_pow
#print axioms exp_prime_sum_le_logScale_pow
#print axioms prime_product_le_logScale_pow
end GPY.PrimeReciprocalProduct
