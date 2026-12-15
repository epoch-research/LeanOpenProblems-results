import Submission.GPY.MellinFrequency
import Submission.GPY.PositiveEllLocal

/-!
# Exact identities for local GPY errors

Each normalized local-divisor-sum error is exactly the integral of the
actual-minus-model frequency difference.  This is an identity, not an
asymptotic estimate; the control of the frequency tails is separate.
-/

open Complex Real Finset Filter Set MeasureTheory
open scoped Topology BigOperators ArithmeticFunction
set_option maxHeartbeats 3000000
namespace GPY.MellinDifferenceIdentities
open GPY.EulerAbsolute GPY.EulerLimit GPY.ScaledMellinIntegral GPY.ScaledIntegrability
open GPY.MellinFrequency GPY.PoleKernel GPY.ModelIntegral GPY.RootDensity
open GPY.LocalScaling GPY.SingularConvergence GPY.ScaledEulerPointwise

/-- Fubini and integrability give the exact full integral of the
actual-minus-model difference. -/
theorem integral_frequencyDifference (d u : ℕ) (hu : 0 < u)
    (ν : ArithmeticFunction ℝ) (C L : ℝ) (hC : 0 ≤ C) (hL : 0 < L) (σ : ℂ)
    (hν : ∀ p, p.Prime → ‖(ν p : ℂ)‖ ≤ C / (p : ℝ)) :
    (∫ z : ℝ × ℝ, frequencyDifference d u ν L σ z ∂(volume.prod volume)) =
      (∫ t : ℝ, ∫ w : ℝ, scaledIntegrand d (d + u) ν L t w) -
        σ * (∫ t : ℝ, ∫ w : ℝ, poleIntegrand d u u 1 1 t w) := by
  have ha := scaledIntegrand_integrable d (d + u) (by omega) ν C L hC hL hν
  have hp := poleIntegrand_integrable d u u hu hu 1 1 (by norm_num)
  have heq : frequencyDifference d u ν L σ =
      (fun z => scaledIntegrand d (d + u) ν L z.1 z.2) -
        fun z => σ * poleIntegrand d u u 1 1 z.1 z.2 := by
    funext z
    exact frequencyDifference_eq d u ν L σ z
  rw [heq]
  change (∫ z : ℝ × ℝ, scaledIntegrand d (d + u) ν L z.1 z.2 -
      σ * poleIntegrand d u u 1 1 z.1 z.2 ∂(volume.prod volume)) = _
  rw [MeasureTheory.integral_sub ha (hp.const_mul σ), MeasureTheory.integral_const_mul]
  rw [MeasureTheory.integral_prod _ ha, MeasureTheory.integral_prod _ hp]

/-- Exact identity for the normalized unweighted local error. -/
theorem mass_error_eq_frequency_integral (R k ell : ℕ) (S : Finset ℕ)
    (hR : 2 ≤ R) (hk : S.card = k) (hell : 0 < ell) :
    ((pointMass R k ell S - pointMassConstant k ell * singularSeries S : ℝ) : ℂ) =
      mellinNorm ^ 2 * ∫ z : ℝ × ℝ,
        frequencyDifference k ell (massDensity S) (Real.log (R : ℝ))
          (singularSeries S : ℂ) z ∂(volume.prod volume) := by
  have hL : 0 < Real.log (R : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < R by omega))
  have hν : ∀ p, p.Prime → ‖(massDensity S p : ℂ)‖ ≤ (k : ℝ) / (p : ℝ) := by
    intro p hp
    simpa only [hk] using massDensity_prime_norm_le S hp
  have hF := integral_frequencyDifference k ell hell (massDensity S) k (Real.log (R : ℝ))
    (Nat.cast_nonneg k) hL (singularSeries S : ℂ) hν
  have hactual := pointMass_eq_scaled_integral R k ell S hR hk (by omega)
  have hmodel := mass_pole_integral k ell hell 1 1 (by norm_num) (by norm_num)
  simp only [one_pow, mul_one] at hmodel
  rw [hF]
  push_cast
  calc
    _ = (pointMass R k ell S : ℂ) - (singularSeries S : ℂ) * (pointMassConstant k ell : ℂ) := by ring
    _ = (mellinNorm ^ 2 * (∫ t : ℝ, ∫ w : ℝ,
        scaledIntegrand k (k + ell) (massDensity S) (Real.log (R : ℝ)) t w)) -
      (singularSeries S : ℂ) * (mellinNorm ^ 2 * (∫ t : ℝ, ∫ w : ℝ,
        poleIntegrand k ell ell 1 1 t w)) := by rw [← hactual, hmodel]
    _ = _ := by ring

/-- Exact identity for one prime shift outside the tuple. -/
theorem outside_error_eq_frequency_integral (R k ell h : ℕ) (S : Finset ℕ)
    (hR : 2 ≤ R) (hk : S.card = k) (hell : 0 < ell) (hh : h ∉ S) :
    ((pointOutside R k ell h S - pointMassConstant k ell * singularSeries (insert h S) : ℝ) : ℂ) =
      mellinNorm ^ 2 * ∫ z : ℝ × ℝ,
        frequencyDifference k ell (primeDensity S h) (Real.log (R : ℝ))
          (singularSeries (insert h S) : ℂ) z ∂(volume.prod volume) := by
  have hL : 0 < Real.log (R : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < R by omega))
  have hν : ∀ p, p.Prime → ‖(primeDensity S h p : ℂ)‖ ≤ (2 * (k : ℝ)) / (p : ℝ) := by
    intro p hp
    simpa only [hk] using primeDensity_prime_norm_le S h hp
  have hdensity : 0 ≤ 2 * (k : ℝ) := by positivity
  have hF := integral_frequencyDifference k ell hell (primeDensity S h) (2 * (k : ℝ))
    (Real.log (R : ℝ)) hdensity hL (singularSeries (insert h S) : ℂ) hν
  have hactual := pointOutside_eq_scaled_integral R k ell h S hR hk (by omega) hh
  have hmodel := mass_pole_integral k ell hell 1 1 (by norm_num) (by norm_num)
  simp only [one_pow, mul_one] at hmodel
  rw [hF]
  push_cast
  calc
    _ = (pointOutside R k ell h S : ℂ) -
        (singularSeries (insert h S) : ℂ) * (pointMassConstant k ell : ℂ) := by ring
    _ = (mellinNorm ^ 2 * (∫ t : ℝ, ∫ w : ℝ,
        scaledIntegrand k (k + ell) (primeDensity S h) (Real.log (R : ℝ)) t w)) -
      (singularSeries (insert h S) : ℂ) * (mellinNorm ^ 2 * (∫ t : ℝ, ∫ w : ℝ,
        poleIntegrand k ell ell 1 1 t w)) := by rw [← hactual, hmodel]
    _ = _ := by ring

/-- Exact identity for one prime shift inside the tuple. -/
theorem inside_error_eq_frequency_integral (R k ell h : ℕ) (S : Finset ℕ)
    (hR : 2 ≤ R) (hk : S.card = k) (hk0 : 0 < k) (hh : h ∈ S) :
    ((pointInside R k ell h S - pointInsideConstant k ell * singularSeries S : ℝ) : ℂ) =
      mellinNorm ^ 2 * ∫ z : ℝ × ℝ,
        frequencyDifference (k - 1) (ell + 1) (primeDensity S h) (Real.log (R : ℝ))
          (singularSeries S : ℂ) z ∂(volume.prod volume) := by
  have hL : 0 < Real.log (R : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < R by omega))
  have hν : ∀ p, p.Prime → ‖(primeDensity S h p : ℂ)‖ ≤ (2 * (k : ℝ)) / (p : ℝ) := by
    intro p hp
    simpa only [hk] using primeDensity_prime_norm_le S h hp
  have hdensity : 0 ≤ 2 * (k : ℝ) := by positivity
  have hF := integral_frequencyDifference (k - 1) (ell + 1) (by omega) (primeDensity S h)
    (2 * (k : ℝ)) (Real.log (R : ℝ)) hdensity hL (singularSeries S : ℂ) hν
  have hactual := pointInside_eq_scaled_integral R k ell h S hR hk hk0 hh
  have hmodel := inside_pole_integral k ell hk0 1 1 (by norm_num) (by norm_num)
  simp only [one_pow, mul_one] at hmodel
  rw [hF, show k - 1 + (ell + 1) = k + ell by omega]
  push_cast
  calc
    _ = (pointInside R k ell h S : ℂ) - (singularSeries S : ℂ) * (pointInsideConstant k ell : ℂ) := by ring
    _ = (mellinNorm ^ 2 * (∫ t : ℝ, ∫ w : ℝ,
        scaledIntegrand (k - 1) (k + ell) (primeDensity S h) (Real.log (R : ℝ)) t w)) -
      (singularSeries S : ℂ) * (mellinNorm ^ 2 * (∫ t : ℝ, ∫ w : ℝ,
        poleIntegrand (k - 1) (ell + 1) (ell + 1) 1 1 t w)) := by rw [← hactual, hmodel]
    _ = _ := by ring

#print axioms integral_frequencyDifference
#print axioms mass_error_eq_frequency_integral
#print axioms outside_error_eq_frequency_integral
#print axioms inside_error_eq_frequency_integral
end GPY.MellinDifferenceIdentities
