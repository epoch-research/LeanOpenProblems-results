import Submission.GPY.MixedFrequency

/-!
# Uniform mixed local GPY evaluations for highly smooth weights

For two fixed high-smoothing logarithmic degrees, the normalized mixed lcm
form has the exact GPY binomial/factorial asymptotic uniformly over the
logarithmic windows.  The result applies to the mass density and to both
inside/outside prime-conditioned densities.  It is unconditional but does
not by itself establish the small-gap theorem.
-/

open Complex Real Finset Filter Set MeasureTheory
open scoped Topology BigOperators ArithmeticFunction
set_option maxHeartbeats 7000000
namespace GPY.MixedHighSmoothLocal
open GPY.EulerAbsolute GPY.EulerLimit GPY.ScaledMellinIntegral GPY.ScaledIntegrability
open GPY.MellinFrequency GPY.MellinTails GPY.PoleKernel GPY.ModelIntegral
open GPY.HighSmoothTail GPY.GrowingRadius GPY.GrowingBox GPY.ExtremeFrequency
open GPY.MixedFiniteIntegral GPY.MixedScaledIntegral GPY.MixedFrequency GPY.SelbergBridge
open GPY.RootDensity GPY.SingularConvergence GPY.ScaledEulerPointwise GPY.TupleShiftSets
open GPY.DivisorExpansion

/-- Mixed local lcm form normalized by the degree of its pole model. -/
noncomputable def mixedPoint (R k ell₁ ell₂ d : ℕ) (S : Finset ℕ)
    (ν : ArithmeticFunction ℝ) : ℝ :=
  localBilinear (primorial R) ν (paddedWeight R (gpyCoefficient R ell₁ S))
    (paddedWeight R (gpyCoefficient R ell₂ S)) /
      Real.log (R : ℝ) ^ ((k + ell₁) + (k + ell₂) - d)

/-- Mixed pole-model coefficient. -/
noncomputable def mixedConstant (d u v : ℕ) : ℝ :=
  (Nat.choose (u + v) u : ℝ) / ((u + v + d).factorial : ℝ)

/-- The full mixed normalized error is exactly the integral of the
actual-minus-model frequency difference. -/
theorem mixed_error_eq_frequency_integral (R k ell₁ ell₂ d : ℕ) (S : Finset ℕ)
    (hR : 2 ≤ R) (hk : S.card = k) (hd : d ≤ k) (he₁ : 0 < ell₁) (he₂ : 0 < ell₂)
    (ν : ArithmeticFunction ℝ) (hνmult : ν.IsMultiplicative) (C : ℝ) (hC : 0 ≤ C)
    (hν : ∀ p, p.Prime → ‖(ν p : ℂ)‖ ≤ C / (p : ℝ)) (σ : ℝ) :
    ((mixedPoint R k ell₁ ell₂ d S ν -
      mixedConstant d (k + ell₁ - d) (k + ell₂ - d) * σ : ℝ) : ℂ) =
      mellinNorm ^ 2 * ∫ z : ℝ × ℝ,
        mixedFrequencyDifference d (k + ell₁ - d) (k + ell₂ - d) ν
          (Real.log (R : ℝ)) (σ : ℂ) z ∂(volume.prod volume) := by
  let u := k + ell₁ - d
  let v := k + ell₂ - d
  have hu : 0 < u := by dsimp [u]; omega
  have hv : 0 < v := by dsimp [v]; omega
  have hdu : d + u = k + ell₁ := by dsimp [u]; omega
  have hdv : d + v = k + ell₂ := by dsimp [v]; omega
  have hL : 0 < Real.log (R : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < R by omega))
  have hF := integral_mixedFrequencyDifference d u v hu hv ν C (Real.log (R : ℝ))
    hC hL (σ : ℂ) hν
  have hactual := bilinear_eq_scaled_integral R k ell₁ ell₂ d S hR hk (by omega) (by omega)
    (by omega) ν hνmult C hC hν
  have hmodel := pole_integral_all d u v hu hv 1 1 (by norm_num) (by norm_num)
  simp only [one_pow, mul_one] at hmodel
  rw [hF]
  change ((mixedPoint R k ell₁ ell₂ d S ν - mixedConstant d u v * σ : ℝ) : ℂ) = _
  have hactual' : (mixedPoint R k ell₁ ell₂ d S ν : ℂ) =
      mellinNorm ^ 2 * ∫ t : ℝ, ∫ w : ℝ,
        mixedScaledIntegrand d (d + u) (d + v) ν (Real.log (R : ℝ)) t w := by
    unfold mixedPoint
    simp only [Complex.ofReal_div, Complex.ofReal_pow]
    rw [hdu, hdv]
    exact hactual
  have hmodel' : mellinNorm ^ 2 * (∫ t : ℝ, ∫ w : ℝ, poleIntegrand d u v 1 1 t w) =
      (mixedConstant d u v : ℂ) := by
    simpa only [mixedConstant, Complex.ofReal_div, Complex.ofReal_natCast] using hmodel
  push_cast
  calc
    _ = (mixedPoint R k ell₁ ell₂ d S ν : ℂ) - (σ : ℂ) * (mixedConstant d u v : ℂ) := by ring
    _ = (mellinNorm ^ 2 * (∫ t : ℝ, ∫ w : ℝ,
        mixedScaledIntegrand d (d + u) (d + v) ν (Real.log (R : ℝ)) t w)) -
      (σ : ℂ) * (mellinNorm ^ 2 * (∫ t : ℝ, ∫ w : ℝ,
        poleIntegrand d u v 1 1 t w)) := by rw [← hactual', hmodel']
    _ = _ := by ring

/-- Uniform mass mixed-frequency box bound, simultaneously for all positive
residual degrees. -/
theorem mass_mixed_growing_box_uniform (k : ℕ) (A : ℝ) (hA : 0 ≤ A)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ (H : ℕ) (S : Finset ℕ),
      (H : ℝ) ≤ A * L → S.card = k → S.sup id ≤ H →
      ∀ u v : ℕ, 0 < u → 0 < v →
      ‖∫ z in frequencyBox (radius k L),
        mixedFrequencyDifference k u v (massDensity S) L (singularSeries S : ℂ) z
          ∂(volume.prod volume)‖ ≤ ε := by
  let M : ℝ := kernelMass 1 ^ 2
  let η : ℝ := ε / (M + 1)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hη : 0 < η := by dsimp [η]; positivity
  filter_upwards [mass_raw_uniform_on_growing_box k A hA η hη] with L hbox H S hH hk hs u v hu hv
  have hp : ∀ z ∈ frequencyBox (radius k L),
      ‖(L : ℂ) ^ k * rawProduct (massDensity S) (1 / L) (z.1 / L) (z.2 / L) -
        (singularSeries S : ℂ) *
          ((line 1 z.1 * line 1 z.2) / (line 1 z.1 + line 1 z.2)) ^ k‖ ≤ η := by
    intro z hz
    have hz1 : z.1 ∈ Set.Icc (-(radius k L)) (radius k L) := hz.1
    have hz2 : z.2 ∈ Set.Icc (-(radius k L)) (radius k L) := hz.2
    exact hbox H S hH hk hs z.1 z.2 (abs_le.mpr hz1) (abs_le.mpr hz2)
  have h := norm_mixed_frequency_box_le k u v 1 (by omega) (by omega) (by omega)
    (massDensity S) L (singularSeries S : ℂ) (radius k L) η hη.le hp
  have hηM : η * M ≤ ε := by
    dsimp [η]
    have hd : 0 < M + 1 := by linarith
    calc
      (ε / (M + 1)) * M = (ε * M) / (M + 1) := by ring
      _ ≤ ε := (div_le_iff₀ hd).2 (by nlinarith)
  exact h.trans hηM

/-- The analogous mixed box bound for all prime-conditioned densities and
all positive residual degrees. -/
theorem prime_mixed_growing_box_uniform (k : ℕ) (A : ℝ) (hA : 0 ≤ A)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ (H : ℕ) (S : Finset ℕ) (h : ℕ),
      (H : ℝ) ≤ A * L → S.card = k → S.sup id ≤ H → h ≤ H →
      ∀ u v : ℕ, 0 < u → 0 < v →
      ‖∫ z in frequencyBox (radius k L),
        mixedFrequencyDifference (GPY.PrimeEulerAnalytic.degree S h) u v (primeDensity S h) L
          (singularSeries (insert h S) : ℂ) z ∂(volume.prod volume)‖ ≤ ε := by
  let M : ℝ := kernelMass 1 ^ 2
  let η : ℝ := ε / (M + 1)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hη : 0 < η := by dsimp [η]; positivity
  filter_upwards [prime_raw_uniform_on_growing_box k A hA η hη] with L hbox H S h hH hk hs hh u v hu hv
  let d := GPY.PrimeEulerAnalytic.degree S h
  have hp : ∀ z ∈ frequencyBox (radius k L),
      ‖(L : ℂ) ^ d * rawProduct (primeDensity S h) (1 / L) (z.1 / L) (z.2 / L) -
        (singularSeries (insert h S) : ℂ) *
          ((line 1 z.1 * line 1 z.2) / (line 1 z.1 + line 1 z.2)) ^ d‖ ≤ η := by
    intro z hz
    have hz1 : z.1 ∈ Set.Icc (-(radius k L)) (radius k L) := hz.1
    have hz2 : z.2 ∈ Set.Icc (-(radius k L)) (radius k L) := hz.2
    exact hbox H S h hH hk hs hh z.1 z.2 (abs_le.mpr hz1) (abs_le.mpr hz2)
  have hbound := norm_mixed_frequency_box_le d u v 1 (by omega) (by omega) (by omega)
    (primeDensity S h) L (singularSeries (insert h S) : ℂ) (radius k L) η hη.le hp
  have hηM : η * M ≤ ε := by
    dsimp [η]
    have hd : 0 < M + 1 := by linarith
    calc
      (ε / (M + 1)) * M = (ε * M) / (M + 1) := by ring
      _ ≤ ε := (div_le_iff₀ hd).2 (by nlinarith)
  exact hbound.trans hηM

/-- Unconditional mixed local mass evaluation for two high-smoothing degrees. -/
theorem mixed_mass_evaluation_high_smoothing (k ell₁ ell₂ : ℕ)
    (he₁ : smoothThreshold k ≤ ell₁) (he₂ : smoothThreshold k ≤ ell₂)
    (A : ℝ) (hA : 0 ≤ A) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ R : ℕ in atTop, ∀ H : ℕ, (H : ℝ) ≤ A * Real.log (R : ℝ) →
      ∀ S ∈ tupleWindow H k,
        |mixedPoint R k ell₁ ell₂ k S (massDensity S) -
          mixedConstant k ell₁ ell₂ * singularSeries S| ≤ ε := by
  have he₁0 : 0 < ell₁ := (smoothThreshold_pos k).trans_le he₁
  have he₂0 : 0 < ell₂ := (smoothThreshold_pos k).trans_le he₂
  let E : ℝ := ‖mellinNorm ^ 2‖
  let η : ℝ := ε / (2 * (E + 1))
  have hE : 0 ≤ E := norm_nonneg _
  have hη : 0 < η := by dsimp [η]; positivity
  have hEη : E * (2 * η) ≤ ε := by
    dsimp [η]
    have hden : 0 < 2 * (E + 1) := by positivity
    have hbound : (E * (2 * ε)) / (2 * (E + 1)) ≤ ε :=
      (div_le_iff₀ hden).2 (by nlinarith)
    calc
      _ = (E * (2 * ε)) / (2 * (E + 1)) := by ring
      _ ≤ ε := hbound
  have hlog : Tendsto (fun R : ℕ => Real.log (R : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hbox := hlog.eventually (mass_mixed_growing_box_uniform k A hA η hη)
  have htail := hlog.eventually (mixed_high_smooth_tail_uniform k η hη)
  have hseries := hlog.eventually (mass_singularSeries_le_scale k A hA)
  filter_upwards [eventually_ge_atTop 2, hbox, htail, hseries]
    with R hR hboxR htailR hseriesR H hH S hS
  obtain ⟨hcard, hsup, hshifts⟩ := tupleWindow_bounds hS
  have hL : 0 < Real.log (R : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < R by omega))
  have hν : ∀ p, p.Prime → ‖(massDensity S p : ℂ)‖ ≤ (k : ℝ) / (p : ℝ) := by
    intro p hp
    simpa only [hcard] using massDensity_prime_norm_le S hp
  have hν' : ∀ p, p.Prime → ‖(massDensity S p : ℂ)‖ ≤ (2 * (k : ℝ)) / (p : ℝ) := by
    intro p hp
    calc
      _ ≤ (k : ℝ) / (p : ℝ) := hν p hp
      _ ≤ (2 * (k : ℝ)) / (p : ℝ) := by
        apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg p)
        nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have hF := mixedFrequencyDifference_integrable k ell₁ ell₂ he₁0 he₂0 (massDensity S) k
    (Real.log (R : ℝ)) (Nat.cast_nonneg k) hL (singularSeries S : ℂ) hν
  have heq := mixed_error_eq_frequency_integral R k ell₁ ell₂ k S hR hcard (le_refl k)
    he₁0 he₂0 (massDensity S) (massDensity_multiplicative S) k (Nat.cast_nonneg k) hν
    (singularSeries S)
  simp only [Nat.add_sub_cancel_left] at heq
  have hb := hboxR H S hH hcard hsup ell₁ ell₂ he₁0 he₂0
  have ht := htailR k ell₁ ell₂ (le_refl k) he₁ he₂ (massDensity S) hν'
    (singularSeries S : ℂ) (hseriesR H S hH hcard hsup)
  exact (normalized_error_le_of_box_tail _ _ hF (radius k (Real.log (R : ℝ))) η
    hη.le heq hb ht).trans hEη

/-- Unconditional mixed prime-conditioned local evaluation, with the exact
effective pole degree.  Both inside and outside shifts are included. -/
theorem mixed_prime_evaluation_high_smoothing (k ell₁ ell₂ : ℕ)
    (he₁ : smoothThreshold k ≤ ell₁) (he₂ : smoothThreshold k ≤ ell₂)
    (A : ℝ) (hA : 0 ≤ A) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ R : ℕ in atTop, ∀ H : ℕ, (H : ℝ) ≤ A * Real.log (R : ℝ) →
      ∀ S ∈ tupleWindow H k, ∀ h ≤ H,
        |mixedPoint R k ell₁ ell₂ (GPY.PrimeEulerAnalytic.degree S h) S (primeDensity S h) -
          mixedConstant (GPY.PrimeEulerAnalytic.degree S h)
            (k + ell₁ - GPY.PrimeEulerAnalytic.degree S h)
            (k + ell₂ - GPY.PrimeEulerAnalytic.degree S h) * singularSeries (insert h S)| ≤ ε := by
  have he₁0 : 0 < ell₁ := (smoothThreshold_pos k).trans_le he₁
  have he₂0 : 0 < ell₂ := (smoothThreshold_pos k).trans_le he₂
  let E : ℝ := ‖mellinNorm ^ 2‖
  let η : ℝ := ε / (2 * (E + 1))
  have hE : 0 ≤ E := norm_nonneg _
  have hη : 0 < η := by dsimp [η]; positivity
  have hEη : E * (2 * η) ≤ ε := by
    dsimp [η]
    have hden : 0 < 2 * (E + 1) := by positivity
    have hbound : (E * (2 * ε)) / (2 * (E + 1)) ≤ ε :=
      (div_le_iff₀ hden).2 (by nlinarith)
    calc
      _ = (E * (2 * ε)) / (2 * (E + 1)) := by ring
      _ ≤ ε := hbound
  have hlog : Tendsto (fun R : ℕ => Real.log (R : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hbox := hlog.eventually (prime_mixed_growing_box_uniform k A hA η hη)
  have htail := hlog.eventually (mixed_high_smooth_tail_uniform k η hη)
  have hseries := hlog.eventually (prime_singularSeries_le_scale k A hA)
  filter_upwards [eventually_ge_atTop 2, hbox, htail, hseries]
    with R hR hboxR htailR hseriesR H hH S hS h hh
  obtain ⟨hcard, hsup, hshifts⟩ := tupleWindow_bounds hS
  let d := GPY.PrimeEulerAnalytic.degree S h
  let u := k + ell₁ - d
  let v := k + ell₂ - d
  have hd : d ≤ k := by
    simpa only [d, hcard] using GPY.UniformEulerFactors.prime_degree_le_card S h
  have hu : smoothThreshold k ≤ u := by dsimp [u]; omega
  have hv : smoothThreshold k ≤ v := by dsimp [v]; omega
  have hu0 : 0 < u := (smoothThreshold_pos k).trans_le hu
  have hv0 : 0 < v := (smoothThreshold_pos k).trans_le hv
  have hL : 0 < Real.log (R : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < R by omega))
  have hν : ∀ p, p.Prime → ‖(primeDensity S h p : ℂ)‖ ≤ (2 * (k : ℝ)) / (p : ℝ) := by
    intro p hp
    simpa only [hcard] using primeDensity_prime_norm_le S h hp
  have hdens : 0 ≤ 2 * (k : ℝ) := by positivity
  have hF := mixedFrequencyDifference_integrable d u v hu0 hv0 (primeDensity S h) (2 * (k : ℝ))
    (Real.log (R : ℝ)) hdens hL (singularSeries (insert h S) : ℂ) hν
  have heq := mixed_error_eq_frequency_integral R k ell₁ ell₂ d S hR hcard hd he₁0 he₂0
    (primeDensity S h) (primeDensity_multiplicative S h) (2 * (k : ℝ)) hdens hν
    (singularSeries (insert h S))
  have hb := hboxR H S h hH hcard hsup hh u v hu0 hv0
  have ht := htailR d u v hd hu hv (primeDensity S h) hν
    (singularSeries (insert h S) : ℂ) (hseriesR H S h hH hcard hsup hh)
  exact (normalized_error_le_of_box_tail _ _ hF (radius k (Real.log (R : ℝ))) η
    hη.le heq hb ht).trans hEη

#print axioms mixed_error_eq_frequency_integral
#print axioms mass_mixed_growing_box_uniform
#print axioms prime_mixed_growing_box_uniform
#print axioms mixed_mass_evaluation_high_smoothing
#print axioms mixed_prime_evaluation_high_smoothing
end GPY.MixedHighSmoothLocal
