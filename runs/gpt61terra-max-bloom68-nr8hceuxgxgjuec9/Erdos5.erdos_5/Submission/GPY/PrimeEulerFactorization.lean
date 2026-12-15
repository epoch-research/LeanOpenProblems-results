import Submission.GPY.PrimeEulerAnalytic

/-!
# Identifying the normalized prime-conditioned Euler product

The product is the zeta-normalization of the finite reduced-root lcm sum;
at the origin it equals the singular series of the tuple enlarged by the
prime shift.  Both inside and outside shifts, including inadmissible tuples,
are covered.  This is not a proof of the uniform truncated-divisor limits.
-/

open Complex Filter Finset Real
open scoped Topology BigOperators ArithmeticFunction ArithmeticFunction.Moebius
namespace GPY.PrimeEulerAnalytic
open GPY.LocalAnalytic GPY.MassEulerAnalytic GPY.SingularConvergence GPY.SingularSubsets
open GPY.RootDensity GPY.EulerAtZero GPY.LocalEuler

/-- Exact normalized prime-density Euler factor. -/
theorem factor_eq_normalized_euler (S : Finset ℕ) (h : ℕ) {p : ℕ} (hp : p.Prime) (s t : ℂ) :
    factor S h p (s, t) =
      (1 - (primeDensity S h p : ℂ) * (p : ℂ) ^ (-s) -
          (primeDensity S h p : ℂ) * (p : ℂ) ^ (-t) +
          (primeDensity S h p : ℂ) * (p : ℂ) ^ (-(s + t))) *
        (1 - kernel p (s + t)) ^ (degree S h) /
          denominator (degree S h) (kernel p s) (kernel p t) := by
  have ha := nat_mul_kernel hp.ne_zero s
  have hb := nat_mul_kernel hp.ne_zero t
  have hc := nat_mul_kernel hp.ne_zero (s + t)
  have hnum : 1 - ((p : ℂ) * (primeDensity S h p : ℂ)) *
       (kernel p s + kernel p t - kernel p (s + t)) =
      1 - (primeDensity S h p : ℂ) * (p : ℂ) ^ (-s) -
          (primeDensity S h p : ℂ) * (p : ℂ) ^ (-t) +
          (primeDensity S h p : ℂ) * (p : ℂ) ^ (-(s + t)) := by
    rw [← ha, ← hb, ← hc]
    ring
  simp only [factor, if_pos hp, perturbedNumerator]
  rw [hnum]

/-- Exact finite reduced-root lcm identity after zeta normalization. -/
theorem finite_lcm_normalized_euler (R : ℕ) (S : Finset ℕ) (h : ℕ) (s t : ℂ)
    (hz : (s, t) ∈ region) :
    (∑ d ∈ (primorial R).divisors, ∑ e ∈ (primorial R).divisors,
      ((μ d : ℤ) : ℂ) * (d : ℂ) ^ (-s) *
        (((μ e : ℤ) : ℂ) * (e : ℂ) ^ (-t)) *
          (primeDensity S h (Nat.lcm d e) : ℂ)) *
      (∏ p ∈ (primorial R).primeFactors, (1 - kernel p (s + t)) ^ (degree S h)) =
    (∏ p ∈ (primorial R).primeFactors, factor S h p (s, t)) *
      (∏ p ∈ (primorial R).primeFactors,
        denominator (degree S h) (kernel p s) (kernel p t)) := by
  rw [finite_prime_euler, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  have hprime := Nat.prime_of_mem_primeFactors hp
  rw [factor_eq_normalized_euler S h hprime s t]
  exact (div_mul_cancel₀ _ (denominator_ne_zero_of_region (degree S h) hprime.two_le hz)).symm

/-- The effective degree incorporates both inside and outside shifts. -/
theorem prime_factor_eq_degree (S : Finset ℕ) (h : ℕ) {p : ℕ} (hp : p.Prime) :
    (1 - primeDensity S h p) / (1 - 1 / (p : ℝ)) ^ (degree S h) =
      setLocalFactor p (insert h S) := by
  have hz : 1 - 1 / (p : ℝ) ≠ 0 := ne_of_gt (zeta_factor_pos hp)
  calc
    _ = ((1 - primeDensity S h p) * (1 - 1 / (p : ℝ))) /
        (1 - 1 / (p : ℝ)) ^ (insert h S).card := by
      rw [← degree_add_one S h, pow_succ]
      field_simp
    _ = _ := prime_factor_eq S h hp

/-- Each prime-conditioned factor at zero is a singular-series factor. -/
theorem factor_at_zero (S : Finset ℕ) (h p : ℕ) :
    factor S h p (0, 0) = (primeFactor (insert h S) p : ℂ) := by
  classical
  by_cases hp : p.Prime
  · have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have hb : (1 - (p : ℂ)⁻¹) ≠ 0 := by
      simpa only [kernel_zero] using
        (one_sub_kernel_ne_zero hp.two_le (s := 0) (by norm_num))
    have heq : factor S h p (0, 0) = (1 - (primeDensity S h p : ℂ)) /
        (1 - (p : ℂ)⁻¹) ^ (degree S h) := by
      simp only [factor, if_pos hp, zero_add, kernel_zero, perturbedNumerator, denominator]
      field_simp
      ring
    rw [heq, primeFactor, if_pos hp, ← prime_factor_eq_degree S h hp]
    push_cast
    simp [one_div]
  · simp [factor, primeFactor, hp]

/-- The infinite product at zero equals the augmented tuple singular series. -/
theorem tprod_at_zero (S : Finset ℕ) (h : ℕ) :
    (∏' p : ℕ, factor S h p (0, 0)) = (singularSeries (insert h S) : ℂ) := by
  have hm : Multipliable (fun p => factor S h p (0, 0)) :=
    ((hasProdLocallyUniformlyOn_factor S h).hasProd zero_mem_region).multipliable
  have hC := hm.tendsto_prod_tprod_nat
  have hR : Tendsto (fun N : ℕ => ((∏ p ∈ Finset.range N, primeFactor (insert h S) p : ℝ) : ℂ))
      atTop (𝓝 (singularSeries (insert h S) : ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp (tendsto_singularSeries_product (insert h S))
  have heq : (fun N : ℕ => ∏ p ∈ Finset.range N, factor S h p (0, 0)) =
      (fun N : ℕ => ((∏ p ∈ Finset.range N, primeFactor (insert h S) p : ℝ) : ℂ)) := by
    funext N
    push_cast
    exact Finset.prod_congr rfl (fun p hp => factor_at_zero S h p)
  rw [heq] at hC
  exact tendsto_nhds_unique hC hR

#print axioms factor_eq_normalized_euler
#print axioms finite_lcm_normalized_euler
#print axioms factor_at_zero
#print axioms tprod_at_zero
end GPY.PrimeEulerAnalytic
