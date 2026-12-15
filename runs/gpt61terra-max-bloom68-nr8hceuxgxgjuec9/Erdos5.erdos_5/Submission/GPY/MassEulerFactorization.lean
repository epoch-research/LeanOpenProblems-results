import Submission.GPY.MassEulerAnalytic

/-!
# Identifying the normalized mass product

The locally uniformly convergent product in `MassEulerAnalytic` is the
zeta-normalization of the finite mass-density lcm Euler product.  At the
origin its factors agree exactly with the singular-series factors, and its
infinite product equals the singular series.  These fixed-tuple identities
are not the missing uniform truncated-divisor asymptotics.
-/

open Complex Filter Finset Real
open scoped Topology BigOperators ArithmeticFunction ArithmeticFunction.Moebius
namespace GPY.MassEulerAnalytic
open GPY.LocalAnalytic GPY.SingularConvergence GPY.SingularSubsets GPY.RootDensity GPY.EulerAtZero GPY.LocalEuler

/-- Multiplying the zeta kernel by `p` yields the unshifted Dirichlet kernel. -/
theorem nat_mul_kernel {p : ℕ} (hp : p ≠ 0) (s : ℂ) :
    (p : ℂ) * kernel p s = (p : ℂ) ^ (-s) := by
  have hpC : (p : ℂ) ≠ 0 := by exact_mod_cast hp
  unfold kernel
  have he : -(1 + s) = (-1 : ℂ) + (-s) := by ring
  rw [he, Complex.cpow_add _ _ hpC, Complex.cpow_neg, Complex.cpow_one]
  rw [← mul_assoc, mul_inv_cancel₀ hpC, one_mul]

/-- At a prime the number of occupied residues equals `p` times the mass density. -/
theorem cardResidues_eq_mul_density (S : Finset ℕ) {p : ℕ} (hp : p.Prime) :
    ((setResidues p S).card : ℂ) = (p : ℂ) * (massDensity S p : ℂ) := by
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rw [massDensity_prime p hp S]
  push_cast
  field_simp

/-- The analytic factor is exactly the zeta-normalization of the mass Euler factor. -/
theorem factor_eq_normalized_euler (S : Finset ℕ) {p : ℕ} (hp : p.Prime) (s t : ℂ) :
    factor S p (s, t) =
      (1 - (massDensity S p : ℂ) * (p : ℂ) ^ (-s) -
          (massDensity S p : ℂ) * (p : ℂ) ^ (-t) +
          (massDensity S p : ℂ) * (p : ℂ) ^ (-(s + t))) *
        (1 - kernel p (s + t)) ^ S.card /
          denominator S.card (kernel p s) (kernel p t) := by
  have h := cardResidues_eq_mul_density S hp
  have ha := nat_mul_kernel hp.ne_zero s
  have hb := nat_mul_kernel hp.ne_zero t
  have hc := nat_mul_kernel hp.ne_zero (s + t)
  have hnum : 1 - ((setResidues p S).card : ℂ) *
       (kernel p s + kernel p t - kernel p (s + t)) =
      1 - (massDensity S p : ℂ) * (p : ℂ) ^ (-s) -
          (massDensity S p : ℂ) * (p : ℂ) ^ (-t) +
          (massDensity S p : ℂ) * (p : ℂ) ^ (-(s + t)) := by
    rw [h, ← ha, ← hb, ← hc]
    ring
  simp only [factor, if_pos hp]
  rw [hnum]

/-- The finite normalizing denominator is nonzero in the region. -/
theorem denominator_ne_zero_of_region (k : ℕ) {p : ℕ} (hp : 2 ≤ p)
    {s t : ℂ} (hz : (s, t) ∈ region) :
    denominator k (kernel p s) (kernel p t) ≠ 0 := by
  exact mul_ne_zero (pow_ne_zero _ (one_sub_kernel_ne_zero hp hz.1))
    (pow_ne_zero _ (one_sub_kernel_ne_zero hp hz.2.1))

/-- Exact finite lcm factorization after zeta normalization. -/
theorem finite_lcm_normalized_euler (R : ℕ) (S : Finset ℕ) (s t : ℂ)
    (hz : (s, t) ∈ region) :
    (∑ d ∈ (primorial R).divisors, ∑ e ∈ (primorial R).divisors,
      ((μ d : ℤ) : ℂ) * (d : ℂ) ^ (-s) *
        (((μ e : ℤ) : ℂ) * (e : ℂ) ^ (-t)) *
          (massDensity S (Nat.lcm d e) : ℂ)) *
      (∏ p ∈ (primorial R).primeFactors, (1 - kernel p (s + t)) ^ S.card) =
    (∏ p ∈ (primorial R).primeFactors, factor S p (s, t)) *
      (∏ p ∈ (primorial R).primeFactors, denominator S.card (kernel p s) (kernel p t)) := by
  rw [finite_mass_euler, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  have hprime := Nat.prime_of_mem_primeFactors hp
  rw [factor_eq_normalized_euler S hprime s t]
  exact (div_mul_cancel₀ _ (denominator_ne_zero_of_region S.card hprime.two_le hz)).symm

@[simp] theorem kernel_zero (p : ℕ) : kernel p 0 = (p : ℂ)⁻¹ := by
  simp [kernel, Complex.cpow_neg]

/-- At `(0,0)`, each factor is the complexified singular-series factor. -/
theorem factor_at_zero (S : Finset ℕ) (p : ℕ) :
    factor S p (0, 0) = (primeFactor S p : ℂ) := by
  classical
  by_cases hp : p.Prime
  · have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have hb : (1 - (p : ℂ)⁻¹) ≠ 0 := by
      simpa only [kernel_zero] using
        (one_sub_kernel_ne_zero hp.two_le (s := 0) (by norm_num))
    have hν : (massDensity S p : ℂ) = ((setResidues p S).card : ℂ) / (p : ℂ) := by
      rw [massDensity_prime p hp S]
      push_cast
      rfl
    have heq : factor S p (0, 0) = (1 - (massDensity S p : ℂ)) /
        (1 - (p : ℂ)⁻¹) ^ S.card := by
      simp only [factor, if_pos hp, zero_add, kernel_zero, denominator]
      rw [hν]
      field_simp
      ring
    rw [heq, primeFactor, if_pos hp, ← mass_factor_eq S hp]
    push_cast
    simp [one_div]
  · simp [factor, primeFactor, hp]

/-- The normalized mass Euler product has the singular series as its value. -/
theorem tprod_at_zero (S : Finset ℕ) :
    (∏' p : ℕ, factor S p (0, 0)) = (singularSeries S : ℂ) := by
  have hm : Multipliable (fun p => factor S p (0, 0)) :=
    ((hasProdLocallyUniformlyOn_factor S).hasProd zero_mem_region).multipliable
  have hC := hm.tendsto_prod_tprod_nat
  have hR : Tendsto (fun N : ℕ => ((∏ p ∈ Finset.range N, primeFactor S p : ℝ) : ℂ))
      atTop (𝓝 (singularSeries S : ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp (tendsto_singularSeries_product S)
  have heq : (fun N : ℕ => ∏ p ∈ Finset.range N, factor S p (0, 0)) =
      (fun N : ℕ => ((∏ p ∈ Finset.range N, primeFactor S p : ℝ) : ℂ)) := by
    funext N
    push_cast
    exact Finset.prod_congr rfl (fun p hp => factor_at_zero S p)
  rw [heq] at hC
  exact tendsto_nhds_unique hC hR


#print axioms factor_at_zero
#print axioms tprod_at_zero
#print axioms nat_mul_kernel
#print axioms cardResidues_eq_mul_density
#print axioms factor_eq_normalized_euler
#print axioms finite_lcm_normalized_euler
end GPY.MassEulerAnalytic
