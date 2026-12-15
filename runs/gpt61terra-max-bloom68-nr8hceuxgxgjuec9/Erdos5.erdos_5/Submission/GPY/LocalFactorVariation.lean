import Submission.GPY.KernelVariation

/-!
# Uniform variation of normalized GPY factors

For fixed tuple size, both the mass and the prime-conditioned normalized
Euler factor vary by at most `O_k((‖s‖+‖t‖) log p/p)` on the closed
nonnegative half-plane.  This includes colliding primes and inadmissible
tuples and needs no assumption that any factor is nonzero.
-/

open Complex Real Finset Filter
open scoped Topology BigOperators ArithmeticFunction
set_option maxHeartbeats 5000000
namespace GPY.LocalFactorVariation
open GPY.KernelVariation GPY.FactorLipschitz GPY.UniformEulerFactors
open GPY.LocalAnalytic GPY.MassEulerAnalytic GPY.RootDensity GPY.SingularSubsets

/-- A single constant controls the variation of the rational factor for all
bounded occupancies and all effective degrees up to `k`. -/
theorem generic_factor_variation (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (d : ℕ), d ≤ k → ∀ (v : ℂ), ‖v‖ ≤ 2 * (k : ℝ) →
      ∀ {p : ℕ}, p.Prime → ∀ (s t : ℂ), 0 ≤ s.re → 0 ≤ t.re →
        ‖perturbedNumerator d v (kernel p s) (kernel p t) (kernel p (s + t)) /
            denominator d (kernel p s) (kernel p t) -
          perturbedNumerator d v (kernel p 0) (kernel p 0) (kernel p 0) /
            denominator d (kernel p 0) (kernel p 0)‖ ≤
          C * (‖s‖ + ‖t‖) * (Real.log (p : ℝ) / (p : ℝ)) := by
  obtain ⟨D, hD, hLip⟩ := exists_factor_lipschitz_uniform_degree k
  refine ⟨4 * D, by positivity, ?_⟩
  intro d hd v hv p hp s t hs ht
  have hhalf := reciprocal_prime_le_half hp
  have ha := (norm_kernel_le_reciprocal hp hs).trans hhalf
  have hb := (norm_kernel_le_reciprocal hp ht).trans hhalf
  have hc := (norm_kernel_le_reciprocal hp (s := s + t) (by simp; linarith)).trans hhalf
  have h0 := (norm_kernel_le_reciprocal hp (s := 0) (by simp)).trans hhalf
  have hsmall := hLip d hd v (kernel p s) (kernel p t) (kernel p (s + t))
    (kernel p 0) (kernel p 0) (kernel p 0) hv ha hb hc h0 h0 h0
  have hs' := norm_kernel_sub_zero_le hp hs
  have ht' := norm_kernel_sub_zero_le hp ht
  have hst' := norm_kernel_sub_zero_le hp (s := s + t) (by simp; linarith)
  have hlog : 0 ≤ Real.log (p : ℝ) / (p : ℝ) := by positivity
  have hstnorm := norm_add_le s t
  have hstbound : 2 * ‖s + t‖ * (Real.log (p : ℝ) / (p : ℝ)) ≤
      2 * (‖s‖ + ‖t‖) * (Real.log (p : ℝ) / (p : ℝ)) := by
    nlinarith
  have hsum : ‖kernel p s - kernel p 0‖ + ‖kernel p t - kernel p 0‖ +
      ‖kernel p (s + t) - kernel p 0‖ ≤
        4 * (‖s‖ + ‖t‖) * (Real.log (p : ℝ) / (p : ℝ)) := by
    linarith
  calc
    _ ≤ D * (‖kernel p s - kernel p 0‖ + ‖kernel p t - kernel p 0‖ +
        ‖kernel p (s + t) - kernel p 0‖) := hsmall
    _ ≤ D * (4 * (‖s‖ + ‖t‖) * (Real.log (p : ℝ) / (p : ℝ))) :=
      mul_le_mul_of_nonneg_left hsum hD
    _ = _ := by ring

/-- Uniform mass-factor variation, including colliding residue classes. -/
theorem mass_factor_variation (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : Finset ℕ), S.card = k → ∀ {p : ℕ}, p.Prime →
      ∀ (s t : ℂ), 0 ≤ s.re → 0 ≤ t.re →
        ‖GPY.MassEulerAnalytic.factor S p (s, t) -
          GPY.MassEulerAnalytic.factor S p (0, 0)‖ ≤
            C * (‖s‖ + ‖t‖) * (Real.log (p : ℝ) / (p : ℝ)) := by
  obtain ⟨C, hC, hgeneric⟩ := generic_factor_variation k
  refine ⟨C, hC, ?_⟩
  intro S hk p hp s t hs ht
  have hv : ‖((setResidues p S).card : ℂ)‖ ≤ 2 * (k : ℝ) := by
    have h := norm_mass_occupancy_le S p
    rw [hk] at h
    linarith [show (0 : ℝ) ≤ k by positivity]
  have h := hgeneric S.card (by omega) ((setResidues p S).card : ℂ) hv hp s t hs ht
  simpa only [GPY.MassEulerAnalytic.factor, if_pos hp, perturbedNumerator,
    Prod.fst, Prod.snd, zero_add] using h

/-- Uniform prime-conditioned factor variation for both inside and outside
shifts. -/
theorem prime_factor_variation (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : Finset ℕ), S.card = k → ∀ (h : ℕ) {p : ℕ}, p.Prime →
      ∀ (s t : ℂ), 0 ≤ s.re → 0 ≤ t.re →
        ‖GPY.PrimeEulerAnalytic.factor S h p (s, t) -
          GPY.PrimeEulerAnalytic.factor S h p (0, 0)‖ ≤
            C * (‖s‖ + ‖t‖) * (Real.log (p : ℝ) / (p : ℝ)) := by
  obtain ⟨C, hC, hgeneric⟩ := generic_factor_variation k
  refine ⟨C, hC, ?_⟩
  intro S hk h p hp s t hs ht
  have hd : GPY.PrimeEulerAnalytic.degree S h ≤ k := by
    simpa only [hk] using prime_degree_le_card S h
  have hv : ‖(p : ℂ) * (primeDensity S h p : ℂ)‖ ≤ 2 * (k : ℝ) := by
    simpa only [hk] using norm_prime_occupancy_le S h hp
  have hvar := hgeneric (GPY.PrimeEulerAnalytic.degree S h) hd
    ((p : ℂ) * (primeDensity S h p : ℂ)) hv hp s t hs ht
  simpa only [GPY.PrimeEulerAnalytic.factor, if_pos hp, Prod.fst, Prod.snd, zero_add] using hvar

#print axioms generic_factor_variation
#print axioms mass_factor_variation
#print axioms prime_factor_variation
end GPY.LocalFactorVariation
