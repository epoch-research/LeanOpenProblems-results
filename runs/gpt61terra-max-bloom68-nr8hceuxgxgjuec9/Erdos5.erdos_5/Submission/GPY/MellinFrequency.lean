import Submission.GPY.ScaledIntegrability
import Submission.GPY.UniformRawEuler

/-!
# Compact-frequency analysis of the GPY double Mellin integral

The difference between the actual rescaled Euler integrand and the rational
pole model is integrable.  On any fixed frequency box its integral tends to
zero uniformly over the logarithmic tuple windows needed by GPY.  No estimate
for the complementary unbounded-frequency region is claimed here.
-/

open Complex Real Finset Filter Set MeasureTheory
open scoped Topology BigOperators ArithmeticFunction
set_option maxHeartbeats 3000000
namespace GPY.MellinFrequency
open GPY.EulerAbsolute GPY.EulerLimit GPY.VerticalKernel GPY.ScaledMellinIntegral
open GPY.ScaledIntegrability GPY.PoleKernel GPY.UniformRawEuler
open GPY.SingularConvergence GPY.RootDensity

/-- The difference between the scaled raw product and its pole model,
including the two fixed vertical kernels. -/
noncomputable def frequencyDifference (d u : ℕ) (ν : ArithmeticFunction ℝ)
    (L : ℝ) (σ : ℂ) (z : ℝ × ℝ) : ℂ :=
  unitKernel (d + u) z.1 * unitKernel (d + u) z.2 *
    ((L : ℂ) ^ d * rawProduct ν (1 / L) (z.1 / L) (z.2 / L) -
      σ * ((line 1 z.1 * line 1 z.2) / (line 1 z.1 + line 1 z.2)) ^ d)

/-- This is exactly actual scaled integrand minus singular-series times
pole integrand. -/
theorem frequencyDifference_eq (d u : ℕ) (ν : ArithmeticFunction ℝ)
    (L : ℝ) (σ : ℂ) (z : ℝ × ℝ) :
    frequencyDifference d u ν L σ z =
      scaledIntegrand d (d + u) ν L z.1 z.2 -
        σ * poleIntegrand d u u 1 1 z.1 z.2 := by
  unfold frequencyDifference scaledIntegrand poleIntegrand unitKernel
  ring

/-- Integrability of the actual-minus-model difference. -/
theorem frequencyDifference_integrable (d u : ℕ) (hu : 0 < u)
    (ν : ArithmeticFunction ℝ) (C L : ℝ) (hC : 0 ≤ C) (hL : 0 < L) (σ : ℂ)
    (hν : ∀ p, p.Prime → ‖(ν p : ℂ)‖ ≤ C / (p : ℝ)) :
    Integrable (frequencyDifference d u ν L σ) (volume.prod volume) := by
  have ha := scaledIntegrand_integrable d (d + u) (by omega) ν C L hC hL hν
  have hp := poleIntegrand_integrable d u u hu hu 1 1 (by norm_num)
  have hsub := ha.sub (hp.const_mul σ)
  convert hsub using 1
  funext z
  exact frequencyDifference_eq d u ν L σ z

/-- An integrable separable kernel majorant. -/
noncomputable def kernelMajorant (m : ℕ) (z : ℝ × ℝ) : ℝ :=
  ‖unitKernel m z.1‖ * ‖unitKernel m z.2‖

noncomputable def kernelMass (m : ℕ) : ℝ := ∫ t : ℝ, ‖unitKernel m t‖

theorem kernelMass_nonneg (m : ℕ) : 0 ≤ kernelMass m := by
  unfold kernelMass
  exact integral_nonneg (fun _ => norm_nonneg _)

theorem kernelMajorant_integrable (m : ℕ) (hm : 0 < m) :
    Integrable (kernelMajorant m) (volume.prod volume) := by
  exact ((unitKernel_integrable m hm).norm).mul_prod ((unitKernel_integrable m hm).norm)

theorem integral_kernelMajorant (m : ℕ) :
    (∫ z : ℝ × ℝ, kernelMajorant m z ∂(volume.prod volume)) = kernelMass m ^ 2 := by
  have h := MeasureTheory.integral_prod_mul (μ := (volume : Measure ℝ))
    (ν := (volume : Measure ℝ)) (fun t : ℝ => ‖unitKernel m t‖)
    (fun t : ℝ => ‖unitKernel m t‖)
  simpa only [kernelMajorant, kernelMass, pow_two] using h

/-- A pointwise bound on the scaled-product difference on a frequency box
bounds its integrated contribution by a constant independent of the box. -/
theorem norm_frequency_box_le (d u : ℕ) (hu : 0 < u)
    (ν : ArithmeticFunction ℝ) (L : ℝ) (σ : ℂ) (K η : ℝ) (hη : 0 ≤ η)
    (hpoint : ∀ z ∈ frequencyBox K,
      ‖(L : ℂ) ^ d * rawProduct ν (1 / L) (z.1 / L) (z.2 / L) -
        σ * ((line 1 z.1 * line 1 z.2) / (line 1 z.1 + line 1 z.2)) ^ d‖ ≤ η) :
    ‖∫ z in frequencyBox K, frequencyDifference d u ν L σ z ∂(volume.prod volume)‖ ≤
      η * kernelMass (d + u) ^ 2 := by
  let M : ℝ × ℝ → ℝ := kernelMajorant (d + u)
  have hM : Integrable M (volume.prod volume) := kernelMajorant_integrable _ (by omega)
  have hM0 : ∀ z, 0 ≤ M z := by intro z; dsimp [M, kernelMajorant]; positivity
  have hηM : Integrable (fun z => η * M z) (volume.prod volume) := hM.const_mul η
  have hpoint' : ∀ᵐ z ∂(volume.prod volume).restrict (frequencyBox K),
      ‖frequencyDifference d u ν L σ z‖ ≤ η * M z := by
    filter_upwards [ae_restrict_mem (measurableSet_frequencyBox K)] with z hz
    have hp := hpoint z hz
    unfold frequencyDifference
    rw [norm_mul, norm_mul]
    have hmul := mul_le_mul_of_nonneg_left hp
      (mul_nonneg (norm_nonneg (unitKernel (d + u) z.1)) (norm_nonneg (unitKernel (d + u) z.2)))
    simpa only [M, kernelMajorant, mul_comm, mul_left_comm, mul_assoc] using hmul
  calc
    _ ≤ ∫ z in frequencyBox K, η * M z ∂(volume.prod volume) :=
      norm_integral_le_of_norm_le hηM.restrict hpoint'
    _ ≤ ∫ z, η * M z ∂(volume.prod volume) := by
      apply integral_mono_measure Measure.restrict_le_self _ hηM
      exact Filter.Eventually.of_forall (fun z => mul_nonneg hη (hM0 z))
    _ = η * kernelMass (d + u) ^ 2 := by
      rw [MeasureTheory.integral_const_mul]
      congr 1
      exact integral_kernelMajorant _

/-- The mass actual-minus-model box integral vanishes uniformly in all
fixed-size tuples in a logarithmic window. -/
theorem mass_box_uniform (k ell : ℕ) (hell : 0 < ell) (A K : ℝ)
    (hA : 0 ≤ A) (hK : 0 ≤ K) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ (H : ℕ) (S : Finset ℕ),
      (H : ℝ) ≤ A * L → S.card = k → S.sup id ≤ H →
      ‖∫ z in frequencyBox K,
        frequencyDifference k ell (massDensity S) L (singularSeries S : ℂ) z
          ∂(volume.prod volume)‖ ≤ ε := by
  let M : ℝ := kernelMass (k + ell) ^ 2
  let η : ℝ := ε / (M + 1)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hη : 0 < η := by dsimp [η]; positivity
  filter_upwards [mass_raw_uniform_on_box k A K hA hK η hη] with L hbox H S hH hk hs
  have hp : ∀ z ∈ frequencyBox K,
      ‖(L : ℂ) ^ k * rawProduct (massDensity S) (1 / L) (z.1 / L) (z.2 / L) -
        (singularSeries S : ℂ) *
          ((line 1 z.1 * line 1 z.2) / (line 1 z.1 + line 1 z.2)) ^ k‖ ≤ η := by
    intro z hz
    have hz1 : z.1 ∈ Set.Icc (-K) K := hz.1
    have hz2 : z.2 ∈ Set.Icc (-K) K := hz.2
    exact hbox H S hH hk hs z.1 z.2 (abs_le.mpr hz1) (abs_le.mpr hz2)
  have h := norm_frequency_box_le k ell hell (massDensity S) L (singularSeries S : ℂ) K η hη.le hp
  have hηM : η * M ≤ ε := by
    dsimp [η]
    have hd : 0 < M + 1 := by linarith
    calc
      (ε / (M + 1)) * M = (ε * M) / (M + 1) := by ring
      _ ≤ ε := (div_le_iff₀ hd).2 (by nlinarith)
  exact h.trans hηM

/-- The analogous compact-frequency limit for prime-conditioned Euler
products, with the effective pole degree and any positive remaining degree. -/
theorem prime_box_uniform (k u : ℕ) (hu : 0 < u) (A K : ℝ)
    (hA : 0 ≤ A) (hK : 0 ≤ K) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ (H : ℕ) (S : Finset ℕ) (h : ℕ),
      (H : ℝ) ≤ A * L → S.card = k → S.sup id ≤ H → h ≤ H →
      ‖∫ z in frequencyBox K,
        frequencyDifference (GPY.PrimeEulerAnalytic.degree S h) u (primeDensity S h) L
          (singularSeries (insert h S) : ℂ) z ∂(volume.prod volume)‖ ≤ ε := by
  -- Effective degree lies in `0..k`, so one common kernel-mass bound works.
  let M : ℝ := ∑ d ∈ Finset.range (k + 1), kernelMass (d + u) ^ 2
  let η : ℝ := ε / (M + 1)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hη : 0 < η := by dsimp [η]; positivity
  filter_upwards [prime_raw_uniform_on_box k A K hA hK η hη] with L hbox H S h hH hk hs hh
  let d := GPY.PrimeEulerAnalytic.degree S h
  have hd : d ≤ k := by
    simpa only [d, hk] using GPY.UniformEulerFactors.prime_degree_le_card S h
  have hMd : kernelMass (d + u) ^ 2 ≤ M := by
    unfold M
    exact Finset.single_le_sum (fun j hj => sq_nonneg (kernelMass (j + u))) (Finset.mem_range.mpr (by omega))
  have hp : ∀ z ∈ frequencyBox K,
      ‖(L : ℂ) ^ d * rawProduct (primeDensity S h) (1 / L) (z.1 / L) (z.2 / L) -
        (singularSeries (insert h S) : ℂ) *
          ((line 1 z.1 * line 1 z.2) / (line 1 z.1 + line 1 z.2)) ^ d‖ ≤ η := by
    intro z hz
    have hz1 : z.1 ∈ Set.Icc (-K) K := hz.1
    have hz2 : z.2 ∈ Set.Icc (-K) K := hz.2
    exact hbox H S h hH hk hs hh z.1 z.2 (abs_le.mpr hz1) (abs_le.mpr hz2)
  have hbound := norm_frequency_box_le d u hu (primeDensity S h) L
    (singularSeries (insert h S) : ℂ) K η hη.le hp
  have hηM : η * M ≤ ε := by
    dsimp [η]
    have hd : 0 < M + 1 := by linarith
    calc
      (ε / (M + 1)) * M = (ε * M) / (M + 1) := by ring
      _ ≤ ε := (div_le_iff₀ hd).2 (by nlinarith)
  exact hbound.trans ((mul_le_mul_of_nonneg_left hMd hη.le).trans hηM)

#print axioms frequencyDifference_eq
#print axioms frequencyDifference_integrable
#print axioms norm_frequency_box_le
#print axioms mass_box_uniform
#print axioms prime_box_uniform
end GPY.MellinFrequency
