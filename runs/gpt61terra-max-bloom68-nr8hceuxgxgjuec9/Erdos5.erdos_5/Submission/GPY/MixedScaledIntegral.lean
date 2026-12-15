import Submission.GPY.MixedEulerLimit
import Submission.GPY.HighSmoothLocal

/-!
# Mixed GPY local forms on the fixed Mellin lines

A change of variables gives an exact rescaled double-integral identity for
mixed logarithmic degrees.  The corresponding rational model has the exact
binomial/factorial constant already proved in `PoleKernel`.
-/

open Complex Real Finset Filter Set MeasureTheory
open scoped Topology BigOperators ArithmeticFunction
set_option maxHeartbeats 5000000
namespace GPY.MixedScaledIntegral
open GPY.EulerAbsolute GPY.EulerLimit GPY.VerticalKernel GPY.ScaledEulerPointwise
open GPY.MixedFiniteIntegral GPY.MixedEulerLimit GPY.ScaledMellinIntegral GPY.ScaledIntegrability
open GPY.MellinFrequency GPY.PoleKernel GPY.ModelIntegral GPY.RootDensity GPY.SelbergBridge
open GPY.DivisorExpansion GPY.BVQuantitative GPY.Unweighted

/-- Mixed fixed-line raw product integrand. -/
noncomputable def mixedScaledIntegrand (d m n : ℕ) (ν : ArithmeticFunction ℝ)
    (L t u : ℝ) : ℂ :=
  unitKernel m t * unitKernel n u *
    ((L : ℂ) ^ d * rawProduct ν (1 / L) (t / L) (u / L))

/-- Rescale the two frequencies in the mixed infinite Euler integral. -/
theorem mixed_infinite_integral_rescale (R m n d : ℕ) (ν : ArithmeticFunction ℝ)
    (hR : 2 ≤ R) (hd : d ≤ m + n) :
    (∫ t : ℝ, ∫ u : ℝ,
      mixedInfiniteIntegrand R m n (1 / Real.log (R : ℝ)) ν t u) /
        (Real.log (R : ℝ) : ℂ) ^ (m + n - d) =
      ∫ t : ℝ, ∫ u : ℝ, mixedScaledIntegrand d m n ν (Real.log (R : ℝ)) t u := by
  let L : ℝ := Real.log (R : ℝ)
  have hL : 0 < L := Real.log_pos (by exact_mod_cast (show 1 < R by omega))
  have hL0 : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  let F : ℝ → ℝ → ℂ := mixedInfiniteIntegrand R m n (1 / L) ν
  have hscale := double_integral_scale F L hL
  have hpoint (t u : ℝ) : F (t / L) (u / L) =
      (L : ℂ) ^ ((m + 1) + (n + 1) - d) * mixedScaledIntegrand d m n ν L t u := by
    have hkd : d ≤ (m + 1) + (n + 1) := by omega
    have hpow : (L : ℂ) ^ ((m + 1) + (n + 1) - d) * (L : ℂ) ^ d =
        (L : ℂ) ^ ((m + 1) + (n + 1)) := by rw [← pow_add, Nat.sub_add_cancel hkd]
    dsimp [F, mixedInfiniteIntegrand, mixedScaledIntegrand]
    rw [kernel_scale R m hR t, kernel_scale R n hR u]
    have hpow' : (L : ℂ) ^ ((m + 1) + (n + 1) - d) * (L : ℂ) ^ d =
        (L : ℂ) ^ (m + 1) * (L : ℂ) ^ (n + 1) := by
      simpa only [pow_add] using hpow
    calc
      _ = ((L : ℂ) ^ (m + 1) * (L : ℂ) ^ (n + 1)) *
          (unitKernel m t * unitKernel n u * rawProduct ν (1 / L) (t / L) (u / L)) := by ring
      _ = ((L : ℂ) ^ ((m + 1) + (n + 1) - d) * (L : ℂ) ^ d) *
          (unitKernel m t * unitKernel n u * rawProduct ν (1 / L) (t / L) (u / L)) := by rw [hpow']
      _ = _ := by ring
  have hInt : (∫ t : ℝ, ∫ u : ℝ, F (t / L) (u / L)) =
      (L : ℂ) ^ ((m + 1) + (n + 1) - d) *
        ∫ t : ℝ, ∫ u : ℝ, mixedScaledIntegrand d m n ν L t u := by
    simp_rw [hpoint, MeasureTheory.integral_const_mul]
  rw [hInt] at hscale
  have he : (m + 1) + (n + 1) - d = 2 + (m + n - d) := by omega
  rw [he, pow_add] at hscale
  have hL2 : (L : ℂ) ^ 2 ≠ 0 := pow_ne_zero _ hL0
  have hscale' : (∫ t : ℝ, ∫ u : ℝ, F t u) =
      (L : ℂ) ^ (m + n - d) *
        ∫ t : ℝ, ∫ u : ℝ, mixedScaledIntegrand d m n ν L t u := by
    apply (mul_left_cancel₀ hL2)
    simpa only [mul_assoc] using hscale.symm
  change (∫ t : ℝ, ∫ u : ℝ, F t u) / (L : ℂ) ^ (m + n - d) = _
  rw [hscale']
  field_simp
  rfl

/-- Exact normalized mixed local form for an arbitrary admissible density. -/
theorem bilinear_eq_scaled_integral (R k ell₁ ell₂ d : ℕ) (S : Finset ℕ)
    (hR : 2 ≤ R) (hk : S.card = k) (hdeg₁ : 0 < k + ell₁) (hdeg₂ : 0 < k + ell₂)
    (hd : d ≤ (k + ell₁) + (k + ell₂))
    (ν : ArithmeticFunction ℝ) (hνmult : ν.IsMultiplicative) (C : ℝ) (hC : 0 ≤ C)
    (hν : ∀ p, p.Prime → ‖(ν p : ℂ)‖ ≤ C / (p : ℝ)) :
    ((localBilinear (primorial R) ν (paddedWeight R (gpyCoefficient R ell₁ S))
      (paddedWeight R (gpyCoefficient R ell₂ S)) : ℂ) /
        (Real.log (R : ℝ) : ℂ) ^ ((k + ell₁) + (k + ell₂) - d)) =
      mellinNorm ^ 2 * ∫ t : ℝ, ∫ u : ℝ,
        mixedScaledIntegrand d (k + ell₁) (k + ell₂) ν (Real.log (R : ℝ)) t u := by
  let L : ℝ := Real.log (R : ℝ)
  have hL : 0 < L := Real.log_pos (by exact_mod_cast (show 1 < R by omega))
  have hmain := bilinear_eq_infinite_euler_integral R ell₁ ell₂ S (by omega)
    (by omega : 0 < S.card + ell₁) (by omega : 0 < S.card + ell₂)
    ν hνmult C (1 / L) hC (by positivity) hν
  rw [hk] at hmain
  have hrescale := mixed_infinite_integral_rescale R (k + ell₁) (k + ell₂) d ν hR hd
  rw [hmain]
  change mellinNorm ^ 2 * (∫ t : ℝ, ∫ u : ℝ,
      mixedInfiniteIntegrand R (k + ell₁) (k + ell₂) (1 / L) ν t u) /
        (L : ℂ) ^ ((k + ell₁) + (k + ell₂) - d) = _
  rw [mul_div_assoc, hrescale]

/-- Mixed actual-minus-pole frequency integrand. -/
noncomputable def mixedFrequencyDifference (d u v : ℕ) (ν : ArithmeticFunction ℝ)
    (L : ℝ) (σ : ℂ) (z : ℝ × ℝ) : ℂ :=
  unitKernel (d + u) z.1 * unitKernel (d + v) z.2 *
    ((L : ℂ) ^ d * rawProduct ν (1 / L) (z.1 / L) (z.2 / L) -
      σ * ((line 1 z.1 * line 1 z.2) / (line 1 z.1 + line 1 z.2)) ^ d)

theorem mixedFrequencyDifference_eq (d u v : ℕ) (ν : ArithmeticFunction ℝ)
    (L : ℝ) (σ : ℂ) (z : ℝ × ℝ) :
    mixedFrequencyDifference d u v ν L σ z =
      mixedScaledIntegrand d (d + u) (d + v) ν L z.1 z.2 -
        σ * poleIntegrand d u v 1 1 z.1 z.2 := by
  unfold mixedFrequencyDifference mixedScaledIntegrand poleIntegrand unitKernel
  ring

/-- Mixed scaled Euler integrands are absolutely integrable on the product
of the fixed unit lines. -/
theorem mixedScaledIntegrand_integrable (d m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (ν : ArithmeticFunction ℝ) (C L : ℝ) (hC : 0 ≤ C) (hL : 0 < L)
    (hν : ∀ p, p.Prime → ‖(ν p : ℂ)‖ ≤ C / (p : ℝ)) :
    Integrable (fun z : ℝ × ℝ => mixedScaledIntegrand d m n ν L z.1 z.2)
      (volume.prod volume) := by
  have hc : 0 < 1 / L := by positivity
  have hraw := scaledRaw_measurable ν C L hC hL hν
  have hkm := unitKernel_continuous m
  have hkn := unitKernel_continuous n
  have hmeas : Measurable (fun z : ℝ × ℝ => mixedScaledIntegrand d m n ν L z.1 z.2) := by
    unfold mixedScaledIntegrand
    exact (((hkm.comp continuous_fst).mul (hkn.comp continuous_snd)).measurable).mul
      (measurable_const.mul hraw)
  have hki := (unitKernel_integrable m hm).norm
  have hkj := (unitKernel_integrable n hn).norm
  let B : ℝ := ‖(L : ℂ) ^ d‖ * productBound C (1 / L)
  have hmajor : Integrable (fun z : ℝ × ℝ =>
      B * (‖unitKernel m z.1‖ * ‖unitKernel n z.2‖)) (volume.prod volume) :=
    (hki.mul_prod hkj).const_mul B
  apply hmajor.mono' hmeas.aestronglyMeasurable
  filter_upwards [] with z
  have hb := norm_rawProduct_le ν C (1 / L) hC hc hν (z.1 / L) (z.2 / L)
  unfold mixedScaledIntegrand
  simp only [norm_mul]
  dsimp [B]
  have hmul := mul_le_mul_of_nonneg_left hb
    (mul_nonneg (mul_nonneg (norm_nonneg (unitKernel m z.1))
      (norm_nonneg (unitKernel n z.2))) (norm_nonneg ((L : ℂ) ^ d)))
  simpa only [mul_assoc, mul_left_comm, mul_comm] using hmul

theorem mixedFrequencyDifference_integrable (d u v : ℕ) (hu : 0 < u) (hv : 0 < v)
    (ν : ArithmeticFunction ℝ) (C L : ℝ) (hC : 0 ≤ C) (hL : 0 < L) (σ : ℂ)
    (hν : ∀ p, p.Prime → ‖(ν p : ℂ)‖ ≤ C / (p : ℝ)) :
    Integrable (mixedFrequencyDifference d u v ν L σ) (volume.prod volume) := by
  have ha := mixedScaledIntegrand_integrable d (d + u) (d + v) (by omega) (by omega)
    ν C L hC hL hν
  have hp := poleIntegrand_integrable d u v hu hv 1 1 (by norm_num)
  have hsub := ha.sub (hp.const_mul σ)
  convert hsub using 1
  funext z
  exact mixedFrequencyDifference_eq d u v ν L σ z

/-- Fubini gives the exact full integral of the mixed frequency difference. -/
theorem integral_mixedFrequencyDifference (d u v : ℕ) (hu : 0 < u) (hv : 0 < v)
    (ν : ArithmeticFunction ℝ) (C L : ℝ) (hC : 0 ≤ C) (hL : 0 < L) (σ : ℂ)
    (hν : ∀ p, p.Prime → ‖(ν p : ℂ)‖ ≤ C / (p : ℝ)) :
    (∫ z : ℝ × ℝ, mixedFrequencyDifference d u v ν L σ z ∂(volume.prod volume)) =
      (∫ t : ℝ, ∫ w : ℝ, mixedScaledIntegrand d (d + u) (d + v) ν L t w) -
        σ * (∫ t : ℝ, ∫ w : ℝ, poleIntegrand d u v 1 1 t w) := by
  have ha := mixedScaledIntegrand_integrable d (d + u) (d + v) (by omega) (by omega)
    ν C L hC hL hν
  have hp := poleIntegrand_integrable d u v hu hv 1 1 (by norm_num)
  have heq : mixedFrequencyDifference d u v ν L σ =
      (fun z => mixedScaledIntegrand d (d + u) (d + v) ν L z.1 z.2) -
        fun z => σ * poleIntegrand d u v 1 1 z.1 z.2 := by
    funext z
    exact mixedFrequencyDifference_eq d u v ν L σ z
  rw [heq]
  change (∫ z : ℝ × ℝ, mixedScaledIntegrand d (d + u) (d + v) ν L z.1 z.2 -
      σ * poleIntegrand d u v 1 1 z.1 z.2 ∂(volume.prod volume)) = _
  rw [MeasureTheory.integral_sub ha (hp.const_mul σ), MeasureTheory.integral_const_mul]
  rw [MeasureTheory.integral_prod _ ha, MeasureTheory.integral_prod _ hp]

#print axioms mixed_infinite_integral_rescale
#print axioms bilinear_eq_scaled_integral
#print axioms mixedFrequencyDifference_eq
#print axioms mixedScaledIntegrand_integrable
#print axioms mixedFrequencyDifference_integrable
#print axioms integral_mixedFrequencyDifference
end GPY.MixedScaledIntegral
