import Submission.GPY.LocalEuler

/-!
# The normalized local Euler factors at the origin

The finite mass and prime-conditioned Euler factors, after removing their
appropriate zeta factors, give exactly the finite singular-series cutoff at
`s = t = 0`.  Passing to the previously verified convergent prime product
identifies the limiting constants for every tuple, including inadmissible
ones.  This is an exact identification of the prospective analytic main
term, not an evaluation of the GPY truncated divisor sums.
-/

open Finset Filter Real
open scoped BigOperators Topology

namespace GPY.EulerAtZero

open GPY.RootDensity GPY.SingularSubsets GPY.SingularConvergence GPY.SingularLower

/-- The elementary zeta Euler factor at a prime is positive. -/
theorem zeta_factor_pos {p : ℕ} (hp : p.Prime) : 0 < 1 - 1 / (p : ℝ) := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  apply sub_pos.mpr
  exact (div_lt_one (by linarith)).2 hp1

/-- The normalized mass-density factor is exactly the singular-series local
factor, without assuming admissibility. -/
theorem mass_factor_eq (S : Finset ℕ) {p : ℕ} (hp : p.Prime) :
    (1 - massDensity S p) / (1 - 1 / (p : ℝ)) ^ S.card = setLocalFactor p S := by
  have hb : (1 - 1 / (p : ℝ)) ^ S.card ≠ 0 :=
    pow_ne_zero _ (ne_of_gt (zeta_factor_pos hp))
  rw [one_sub_massDensity_prime p hp S, mul_div_cancel_right₀ _ hb]

/-- The analogous normalized prime-conditioned factor is the singular
factor of the tuple enlarged by the distinguished prime shift. -/
theorem prime_factor_eq (S : Finset ℕ) (h : ℕ) {p : ℕ} (hp : p.Prime) :
    ((1 - primeDensity S h p) * (1 - 1 / (p : ℝ))) /
      (1 - 1 / (p : ℝ)) ^ (insert h S).card = setLocalFactor p (insert h S) := by
  have hb : (1 - 1 / (p : ℝ)) ^ (insert h S).card ≠ 0 :=
    pow_ne_zero _ (ne_of_gt (zeta_factor_pos hp))
  rw [one_sub_primeDensity_prime p hp S h, mul_div_cancel_right₀ _ hb]

/-- A finite product over primes up to `R` is the established cutoff product
that treats nonprimes as factors of one. -/
theorem prod_primesLE_eq_cutoff (S : Finset ℕ) (R : ℕ) :
    (∏ p ∈ (primorial R).primeFactors, setLocalFactor p S) = cutoff S (R + 1) := by
  classical
  rw [primeFactors_primorial, Nat.primesLE_eq_filter_range, Finset.prod_filter]
  unfold cutoff primeFactor
  apply Finset.prod_congr rfl
  intro p hp
  by_cases hprime : p.Prime <;> simp [hprime]

/-- Exact normalized mass Euler product at the origin. -/
theorem mass_product_at_zero (S : Finset ℕ) (R : ℕ) :
    (∏ p ∈ (primorial R).primeFactors,
      (1 - massDensity S p) / (1 - 1 / (p : ℝ)) ^ S.card) = cutoff S (R + 1) := by
  calc
    _ = ∏ p ∈ (primorial R).primeFactors, setLocalFactor p S := by
      apply Finset.prod_congr rfl
      intro p hp
      exact mass_factor_eq S (Nat.prime_of_mem_primeFactors hp)
    _ = _ := prod_primesLE_eq_cutoff S R

/-- Exact normalized prime-conditioned Euler product at the origin. -/
theorem prime_product_at_zero (S : Finset ℕ) (h R : ℕ) :
    (∏ p ∈ (primorial R).primeFactors,
      ((1 - primeDensity S h p) * (1 - 1 / (p : ℝ))) /
        (1 - 1 / (p : ℝ)) ^ (insert h S).card) = cutoff (insert h S) (R + 1) := by
  calc
    _ = ∏ p ∈ (primorial R).primeFactors, setLocalFactor p (insert h S) := by
      apply Finset.prod_congr rfl
      intro p hp
      exact prime_factor_eq S h (Nat.prime_of_mem_primeFactors hp)
    _ = _ := prod_primesLE_eq_cutoff (insert h S) R

/-- The normalized mass product converges to the tuple's singular series. -/
theorem tendsto_mass_product_at_zero (S : Finset ℕ) :
    Tendsto (fun R : ℕ => ∏ p ∈ (primorial R).primeFactors,
      (1 - massDensity S p) / (1 - 1 / (p : ℝ)) ^ S.card)
      atTop (𝓝 (singularSeries S)) := by
  have h : Tendsto (fun R : ℕ => cutoff S (R + 1)) atTop (𝓝 (singularSeries S)) := by
    simpa only [Function.comp_def, cutoff] using
      (tendsto_singularSeries_product S).comp (Filter.tendsto_add_atTop_nat 1)
  apply h.congr'
  filter_upwards [] with R
  exact (mass_product_at_zero S R).symm

/-- The prime-conditioned product converges to the singular series of the
augmented tuple. -/
theorem tendsto_prime_product_at_zero (S : Finset ℕ) (h : ℕ) :
    Tendsto (fun R : ℕ => ∏ p ∈ (primorial R).primeFactors,
      ((1 - primeDensity S h p) * (1 - 1 / (p : ℝ))) /
        (1 - 1 / (p : ℝ)) ^ (insert h S).card)
      atTop (𝓝 (singularSeries (insert h S))) := by
  have hlim : Tendsto (fun R : ℕ => cutoff (insert h S) (R + 1)) atTop
      (𝓝 (singularSeries (insert h S))) := by
    simpa only [Function.comp_def, cutoff] using
      (tendsto_singularSeries_product (insert h S)).comp (Filter.tendsto_add_atTop_nat 1)
  apply hlim.congr'
  filter_upwards [] with R
  exact (prime_product_at_zero S h R).symm

#print axioms mass_factor_eq
#print axioms prime_factor_eq
#print axioms mass_product_at_zero
#print axioms prime_product_at_zero
#print axioms tendsto_mass_product_at_zero
#print axioms tendsto_prime_product_at_zero

end GPY.EulerAtZero
