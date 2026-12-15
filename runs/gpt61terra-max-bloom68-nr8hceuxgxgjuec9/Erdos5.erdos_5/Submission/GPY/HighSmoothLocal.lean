import Submission.GPY.HighSmoothTail
import Submission.GPY.MellinTails

/-!
# Unconditional local GPY evaluations with high smoothing

The growing-box Euler approximation and the elementary high-smoothing tail
bound yield the normalized local divisor-sum asymptotics uniformly in a
logarithmic window when `ell ≥ smoothThreshold k`.  These theorems are
unconditional.  The threshold is far larger than the critical GPY regime;
these results alone do not imply small prime gaps.
-/

open Complex Real Finset Filter Set MeasureTheory
open scoped Topology BigOperators ArithmeticFunction
set_option maxHeartbeats 5000000
namespace GPY.HighSmoothLocal
open GPY.EulerAbsolute GPY.EulerLimit GPY.ScaledMellinIntegral GPY.ScaledIntegrability
open GPY.MellinFrequency GPY.MellinDifferenceIdentities GPY.MellinTails GPY.PoleKernel GPY.ModelIntegral
open GPY.HighSmoothTail GPY.GrowingRadius GPY.GrowingBox GPY.ExtremeFrequency
open GPY.RootDensity GPY.SingularConvergence GPY.ScaledEulerPointwise GPY.TupleShiftSets
open GPY.LocalScaling

/-- The mass difference integrates to zero uniformly on the expanding box. -/
theorem mass_growing_box_uniform (k ell : ℕ) (hell : 0 < ell) (A : ℝ) (hA : 0 ≤ A)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ (H : ℕ) (S : Finset ℕ),
      (H : ℝ) ≤ A * L → S.card = k → S.sup id ≤ H →
      ‖∫ z in frequencyBox (radius k L),
        frequencyDifference k ell (massDensity S) L (singularSeries S : ℂ) z
          ∂(volume.prod volume)‖ ≤ ε := by
  let M : ℝ := kernelMass (k + ell) ^ 2
  let η : ℝ := ε / (M + 1)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hη : 0 < η := by dsimp [η]; positivity
  filter_upwards [mass_raw_uniform_on_growing_box k A hA η hη] with L hbox H S hH hk hs
  have hp : ∀ z ∈ frequencyBox (radius k L),
      ‖(L : ℂ) ^ k * rawProduct (massDensity S) (1 / L) (z.1 / L) (z.2 / L) -
        (singularSeries S : ℂ) *
          ((line 1 z.1 * line 1 z.2) / (line 1 z.1 + line 1 z.2)) ^ k‖ ≤ η := by
    intro z hz
    have hz1 : z.1 ∈ Set.Icc (-(radius k L)) (radius k L) := hz.1
    have hz2 : z.2 ∈ Set.Icc (-(radius k L)) (radius k L) := hz.2
    exact hbox H S hH hk hs z.1 z.2 (abs_le.mpr hz1) (abs_le.mpr hz2)
  have h := norm_frequency_box_le k ell hell (massDensity S) L (singularSeries S : ℂ)
    (radius k L) η hη.le hp
  have hηM : η * M ≤ ε := by
    dsimp [η]
    have hd : 0 < M + 1 := by linarith
    calc
      (ε / (M + 1)) * M = (ε * M) / (M + 1) := by ring
      _ ≤ ε := (div_le_iff₀ hd).2 (by nlinarith)
  exact h.trans hηM

/-- The prime-conditioned difference integrates to zero on the same
expanding box, uniformly in the distinguished shift. -/
theorem prime_growing_box_uniform (k u : ℕ) (hu : 0 < u) (A : ℝ) (hA : 0 ≤ A)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ (H : ℕ) (S : Finset ℕ) (h : ℕ),
      (H : ℝ) ≤ A * L → S.card = k → S.sup id ≤ H → h ≤ H →
      ‖∫ z in frequencyBox (radius k L),
        frequencyDifference (GPY.PrimeEulerAnalytic.degree S h) u (primeDensity S h) L
          (singularSeries (insert h S) : ℂ) z ∂(volume.prod volume)‖ ≤ ε := by
  let M : ℝ := ∑ d ∈ Finset.range (k + 1), kernelMass (d + u) ^ 2
  let η : ℝ := ε / (M + 1)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hη : 0 < η := by dsimp [η]; positivity
  filter_upwards [prime_raw_uniform_on_growing_box k A hA η hη] with L hbox H S h hH hk hs hh
  let d := GPY.PrimeEulerAnalytic.degree S h
  have hd : d ≤ k := by
    simpa only [d, hk] using GPY.UniformEulerFactors.prime_degree_le_card S h
  have hMd : kernelMass (d + u) ^ 2 ≤ M := by
    unfold M
    exact Finset.single_le_sum (fun j hj => sq_nonneg (kernelMass (j + u)))
      (Finset.mem_range.mpr (by omega))
  have hp : ∀ z ∈ frequencyBox (radius k L),
      ‖(L : ℂ) ^ d * rawProduct (primeDensity S h) (1 / L) (z.1 / L) (z.2 / L) -
        (singularSeries (insert h S) : ℂ) *
          ((line 1 z.1 * line 1 z.2) / (line 1 z.1 + line 1 z.2)) ^ d‖ ≤ η := by
    intro z hz
    have hz1 : z.1 ∈ Set.Icc (-(radius k L)) (radius k L) := hz.1
    have hz2 : z.2 ∈ Set.Icc (-(radius k L)) (radius k L) := hz.2
    exact hbox H S h hH hk hs hh z.1 z.2 (abs_le.mpr hz1) (abs_le.mpr hz2)
  have hbound := norm_frequency_box_le d u hu (primeDensity S h) L
    (singularSeries (insert h S) : ℂ) (radius k L) η hη.le hp
  have hηM : η * M ≤ ε := by
    dsimp [η]
    have hd : 0 < M + 1 := by linarith
    calc
      (ε / (M + 1)) * M = (ε * M) / (M + 1) := by ring
      _ ≤ ε := (div_le_iff₀ hd).2 (by nlinarith)
  exact hbound.trans ((mul_le_mul_of_nonneg_left hMd hη.le).trans hηM)

/-- Unconditional logarithmic-window mass evaluation when the smoothing
parameter is above the explicit threshold. -/
theorem mass_evaluation_high_smoothing (k ell : ℕ) (hell : smoothThreshold k ≤ ell)
    (A : ℝ) (hA : 0 ≤ A) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ R : ℕ in atTop, ∀ H : ℕ, (H : ℝ) ≤ A * Real.log (R : ℝ) →
      ∀ S ∈ tupleWindow H k,
        |pointMass R k ell S - pointMassConstant k ell * singularSeries S| ≤ ε := by
  have hell0 : 0 < ell := (smoothThreshold_pos k).trans_le hell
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
  have hbox := hlog.eventually (mass_growing_box_uniform k ell hell0 A hA η hη)
  have htail := hlog.eventually (high_smooth_tail_uniform k η hη)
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
  have hF := frequencyDifference_integrable k ell hell0 (massDensity S) k (Real.log (R : ℝ))
    (Nat.cast_nonneg k) hL (singularSeries S : ℂ) hν
  have heq := mass_error_eq_frequency_integral R k ell S hR hcard hell0
  have hb := hboxR H S hH hcard hsup
  have ht := htailR k ell (le_refl k) hell (massDensity S) hν' (singularSeries S : ℂ)
    (hseriesR H S hH hcard hsup)
  exact (normalized_error_le_of_box_tail _ _ hF (radius k (Real.log (R : ℝ))) η
    hη.le heq hb ht).trans hEη

/-- Unconditional inside and outside prime-conditioned logarithmic-window
local evaluations for the same high-smoothing range. -/
theorem prime_evaluations_high_smoothing (k ell : ℕ) (hk : 0 < k)
    (hell : smoothThreshold k ≤ ell) (A : ℝ) (hA : 0 ≤ A) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ R : ℕ in atTop, ∀ H : ℕ, (H : ℝ) ≤ A * Real.log (R : ℝ) →
      ∀ S ∈ tupleWindow H k,
        (∀ h ∈ S,
          |pointInside R k ell h S - pointInsideConstant k ell * singularSeries S| ≤ ε) ∧
        (∀ h ∈ Finset.Icc 1 H \ S,
          |pointOutside R k ell h S -
            pointMassConstant k ell * singularSeries (insert h S)| ≤ ε) := by
  have hell0 : 0 < ell := (smoothThreshold_pos k).trans_le hell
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
  have hboxIn := hlog.eventually (prime_growing_box_uniform k (ell + 1) (by omega) A hA η hη)
  have hboxOut := hlog.eventually (prime_growing_box_uniform k ell hell0 A hA η hη)
  have htail := hlog.eventually (high_smooth_tail_uniform k η hη)
  have hseries := hlog.eventually (prime_singularSeries_le_scale k A hA)
  filter_upwards [eventually_ge_atTop 2, hboxIn, hboxOut, htail, hseries]
    with R hR hboxInR hboxOutR htailR hseriesR H hH S hS
  obtain ⟨hcard, hsup, hshifts⟩ := tupleWindow_bounds hS
  have hL : 0 < Real.log (R : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < R by omega))
  have hν (h : ℕ) : ∀ p, p.Prime → ‖(primeDensity S h p : ℂ)‖ ≤
      (2 * (k : ℝ)) / (p : ℝ) := by
    intro p hp
    simpa only [hcard] using primeDensity_prime_norm_le S h hp
  have hdens : 0 ≤ 2 * (k : ℝ) := by positivity
  constructor
  · intro h hh
    have hb := hboxInR H S h hH hcard hsup (hshifts h hh)
    rw [degree_inside S hh, hcard, Finset.insert_eq_of_mem hh] at hb
    have hF := frequencyDifference_integrable (k - 1) (ell + 1) (by omega) (primeDensity S h)
      (2 * (k : ℝ)) (Real.log (R : ℝ)) hdens hL (singularSeries S : ℂ) (hν h)
    have heq := inside_error_eq_frequency_integral R k ell h S hR hcard hk hh
    have hσ := hseriesR H S h hH hcard hsup (hshifts h hh)
    rw [Finset.insert_eq_of_mem hh] at hσ
    have ht := htailR (k - 1) (ell + 1) (by omega) (by omega) (primeDensity S h)
      (hν h) (singularSeries S : ℂ) hσ
    exact (normalized_error_le_of_box_tail _ _ hF (radius k (Real.log (R : ℝ))) η
      hη.le heq hb ht).trans hEη
  · intro h hh
    have hh' := Finset.mem_sdiff.mp hh
    have hb := hboxOutR H S h hH hcard hsup (Finset.mem_Icc.mp hh'.1).2
    rw [degree_outside S hh'.2, hcard] at hb
    have hF := frequencyDifference_integrable k ell hell0 (primeDensity S h)
      (2 * (k : ℝ)) (Real.log (R : ℝ)) hdens hL (singularSeries (insert h S) : ℂ) (hν h)
    have heq := outside_error_eq_frequency_integral R k ell h S hR hcard hell0 hh'.2
    have ht := htailR k ell (le_refl k) hell (primeDensity S h) (hν h)
      (singularSeries (insert h S) : ℂ)
      (hseriesR H S h hH hcard hsup (Finset.mem_Icc.mp hh'.1).2)
    exact (normalized_error_le_of_box_tail _ _ hF (radius k (Real.log (R : ℝ))) η
      hη.le heq hb ht).trans hEη

#print axioms mass_growing_box_uniform
#print axioms prime_growing_box_uniform
#print axioms mass_evaluation_high_smoothing
#print axioms prime_evaluations_high_smoothing
end GPY.HighSmoothLocal
