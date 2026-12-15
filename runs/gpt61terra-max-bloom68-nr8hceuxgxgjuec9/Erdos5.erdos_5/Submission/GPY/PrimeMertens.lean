import Submission.GPY.MertensMangoldt

/-!
# Mertens' first theorem with bounded error

We remove higher prime powers from the LeanPool von Mangoldt estimate.
Their reciprocal-weighted contribution is summable by Mathlib's Chebyshev
`ψ - θ = O(√x)` estimate and its L-series convergence criterion.  Thus the
prime-only sum differs from `log x` by a uniformly bounded amount.  This is
an elementary sieve prerequisite, not the prime number theorem or BV.
-/

open Finset Filter Asymptotics
open scoped BigOperators ArithmeticFunction Topology

namespace GPY.PrimeMertens

open GPY.Mertens

/-- The von Mangoldt weights at non-primes, i.e. at higher prime powers. -/
noncomputable def higherPrimePowerWeight (n : ℕ) : ℝ :=
  if n.Prime then 0 else Λ n

theorem higherPrimePowerWeight_nonneg (n : ℕ) : 0 ≤ higherPrimePowerWeight n := by
  unfold higherPrimePowerWeight
  split_ifs <;> simp [ArithmeticFunction.vonMangoldt_nonneg]

theorem higherPrimePowerWeight_zero : higherPrimePowerWeight 0 = 0 := by
  simp [higherPrimePowerWeight]

/-- Its partial sums are exactly the difference of Chebyshev's functions. -/
theorem higherPrimePowerWeight_sum (n : ℕ) :
    (∑ m ∈ Finset.Icc 1 n, higherPrimePowerWeight m) =
      Chebyshev.psi n - Chebyshev.theta n := by
  classical
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime]
  simp only [Nat.floor_natCast, higherPrimePowerWeight]
  have hset : Finset.Icc 1 n = Finset.Ioc 0 n := by
    ext m
    simp only [Finset.mem_Icc, Finset.mem_Ioc]
    omega
  rw [hset, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro m hm
  by_cases hp : m.Prime <;> simp [hp]

/-- The higher-prime-power prefix has growth `O(√n)`. -/
theorem higherPrimePowerWeight_sum_bigO :
    (fun n : ℕ => ∑ m ∈ Finset.Icc 1 n, higherPrimePowerWeight m)
      =O[atTop] (fun n : ℕ => (n : ℝ) ^ (1 / 2 : ℝ)) := by
  have h := Chebyshev.isBigO_psi_sub_theta_sqrt.comp_tendsto tendsto_natCast_atTop_atTop
  simpa only [higherPrimePowerWeight_sum, Function.comp_def, Pi.sub_apply,
    Real.sqrt_eq_rpow] using h

/-- The higher-prime-power part of `Λ(n)/n` is summable. -/
theorem summable_higherPrimePower_div :
    Summable (fun n : ℕ => higherPrimePowerWeight n / (n : ℝ)) := by
  have h := LSeriesSummable_of_sum_norm_bigO_and_nonneg
    (s := (1 : ℂ)) higherPrimePowerWeight_sum_bigO higherPrimePowerWeight_nonneg
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < (1 : ℂ).re)
  change Summable (LSeries.term (fun n => (higherPrimePowerWeight n : ℂ)) 1) at h
  apply Complex.summable_ofReal.mp
  apply h.congr
  intro n
  rw [LSeries.term_of_ne_zero' (show (1 : ℂ) ≠ 0 by norm_num)]
  simp only [Complex.cpow_one, Complex.ofReal_div, Complex.ofReal_natCast]

/-- The prime-only Mertens partial sum, written over a finite interval. -/
noncomputable def primeMertensPartial (n : ℕ) : ℝ :=
  ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ)

/-- Exact split into prime and higher-prime-power contributions. -/
theorem mertensPartialSum_eq_prime_add_higher (n : ℕ) :
    mertensPartialSum n = primeMertensPartial n +
      ∑ m ∈ Finset.Icc 1 n, higherPrimePowerWeight m / (m : ℝ) := by
  classical
  unfold mertensPartialSum primeMertensPartial
  rw [Finset.sum_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro m hm
  by_cases hp : m.Prime
  · simp [hp, higherPrimePowerWeight, ArithmeticFunction.vonMangoldt_apply_prime hp]
  · simp [hp, higherPrimePowerWeight]

/-- Prime-only Mertens estimate with an absolute bounded error. -/
theorem primeMertensEstimate :
    ∃ C : ℝ, 0 < C ∧ ∀ ⦃n : ℕ⦄, 2 ≤ n →
      |primeMertensPartial n - Real.log (n : ℝ)| ≤ C := by
  obtain ⟨C, hCpos, hC⟩ := mertensEstimate
  let T : ℝ := ∑' n : ℕ, higherPrimePowerWeight n / (n : ℝ)
  have hT : 0 ≤ T := tsum_nonneg (fun n => div_nonneg
    (higherPrimePowerWeight_nonneg n) (Nat.cast_nonneg n))
  refine ⟨C + T, by linarith, ?_⟩
  intro n hn
  let E : ℝ := ∑ m ∈ Finset.Icc 1 n, higherPrimePowerWeight m / (m : ℝ)
  have hE0 : 0 ≤ E := Finset.sum_nonneg (fun m hm => div_nonneg
    (higherPrimePowerWeight_nonneg m) (Nat.cast_nonneg m))
  have hET : E ≤ T := summable_higherPrimePower_div.sum_le_tsum _
    (fun m hm => div_nonneg (higherPrimePowerWeight_nonneg m) (Nat.cast_nonneg m))
  have heq : primeMertensPartial n - Real.log (n : ℝ) =
      (mertensPartialSum n - Real.log (n : ℝ)) - E := by
    rw [mertensPartialSum_eq_prime_add_higher]
    dsimp [E]
    ring
  rw [heq]
  calc
    _ ≤ |mertensPartialSum n - Real.log (n : ℝ)| + |E| := abs_sub _ _
    _ = |mertensPartialSum n - Real.log (n : ℝ)| + E := by rw [abs_of_nonneg hE0]
    _ ≤ C + T := add_le_add (hC hn) hET

#print axioms higherPrimePowerWeight_sum
#print axioms higherPrimePowerWeight_sum_bigO

/-- The prime sum on a half-open natural interval is a difference of the
prime Mertens partial sums. -/
theorem sum_primes_Ioc_eq_sub (w z : ℕ) (hw : 1 ≤ w) (hwz : w ≤ z) :
    (∑ p ∈ (Finset.Ioc w z).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ)) =
      primeMertensPartial z - primeMertensPartial w := by
  classical
  let A := (Finset.Icc 1 z).filter Nat.Prime
  let B := (Finset.Icc 1 w).filter Nat.Prime
  have hBA : B ⊆ A := Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right hwz)
  have hdiff : A \ B = (Finset.Ioc w z).filter Nat.Prime := by
    ext p
    simp only [A, B, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
    by_cases hp : p.Prime <;> simp [hp] <;> omega
  have h := Finset.sum_sdiff (f := fun p : ℕ => Real.log (p : ℝ) / (p : ℝ)) hBA
  rw [hdiff] at h
  change (∑ p ∈ (Finset.Ioc w z).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ)) +
    primeMertensPartial w = primeMertensPartial z at h
  linarith

/-- The standard bounded-error interval form used in the Wirsing/Selberg
sieve hypothesis, for natural endpoints. -/
theorem primeMertens_interval :
    ∃ C : ℝ, 0 < C ∧ ∀ (w z : ℕ), 2 ≤ w → w ≤ z →
      |(∑ p ∈ (Finset.Ioc w z).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ)) -
        Real.log ((z : ℝ) / (w : ℝ))| ≤ C := by
  obtain ⟨C, hCpos, hC⟩ := primeMertensEstimate
  refine ⟨2 * C, by positivity, ?_⟩
  intro w z hw hwz
  have hw0 : (w : ℝ) ≠ 0 := by exact_mod_cast (show w ≠ 0 by omega)
  have hz0 : (z : ℝ) ≠ 0 := by exact_mod_cast (show z ≠ 0 by omega)
  rw [sum_primes_Ioc_eq_sub w z (by omega) hwz, Real.log_div hz0 hw0]
  have heq : primeMertensPartial z - primeMertensPartial w -
      (Real.log (z : ℝ) - Real.log (w : ℝ)) =
      (primeMertensPartial z - Real.log (z : ℝ)) -
        (primeMertensPartial w - Real.log (w : ℝ)) := by ring
  rw [heq]
  calc
    _ ≤ |primeMertensPartial z - Real.log (z : ℝ)| +
        |primeMertensPartial w - Real.log (w : ℝ)| := abs_sub _ _
    _ ≤ C + C := add_le_add (hC (by omega)) (hC hw)
    _ = 2 * C := by ring

#print axioms summable_higherPrimePower_div
#print axioms mertensPartialSum_eq_prime_add_higher
#print axioms primeMertensEstimate

end GPY.PrimeMertens
