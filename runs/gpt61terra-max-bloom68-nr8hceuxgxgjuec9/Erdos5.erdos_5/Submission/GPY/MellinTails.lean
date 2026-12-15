import Submission.GPY.MellinDifferenceIdentities
import Submission.GPY.PositiveEllReduction

/-!
# Isolating the unbounded-frequency obstacle

The propositions `MassFrequencyTails` and `PrimeFrequencyTails` below are
**unproved analytic hypotheses**, not axioms.  They require the integrals
of the *difference* between the actual scaled Euler product and its pole
model over the complement of a frequency box to be uniformly small.  Since
compact-box convergence and the exact integral identities have already
been proved, these hypotheses imply the positive-ell local evaluations and,
combined with small-conductor Siegel--Walfisz, the `C = 0` small-gap result.
-/

open Complex Real Finset Filter Set MeasureTheory
open scoped Topology BigOperators ArithmeticFunction
set_option maxHeartbeats 4000000
namespace GPY.MellinTails
open GPY.EulerAbsolute GPY.EulerLimit GPY.ScaledMellinIntegral GPY.ScaledIntegrability
open GPY.MellinFrequency GPY.MellinDifferenceIdentities GPY.ModelIntegral GPY.RootDensity
open GPY.LocalScaling GPY.SingularConvergence GPY.ScaledEulerPointwise GPY.TupleShiftSets
open GPY.PositiveEllLocal GPY.PositiveEllReduction

/-- **Unproved mass-tail estimate:** the integrated actual-minus-model
frequency tail is uniformly small for `H = O(log R)` and positive `ell`. -/
def MassFrequencyTails : Prop :=
  ∀ (k ell : ℕ), 0 < k → 0 < ell → ∀ (A : ℝ), 0 < A → ∀ ε : ℝ, 0 < ε →
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ R : ℕ in atTop,
      ∀ H : ℕ, (H : ℝ) ≤ A * Real.log (R : ℝ) → ∀ S ∈ tupleWindow H k,
        ‖∫ z in (frequencyBox K)ᶜ,
          frequencyDifference k ell (massDensity S) (Real.log (R : ℝ))
            (singularSeries S : ℂ) z ∂(volume.prod volume)‖ ≤ ε

/-- **Unproved prime-tail estimate:** the corresponding inside and outside
integrated differences are uniformly small. -/
def PrimeFrequencyTails : Prop :=
  ∀ (k ell : ℕ), 0 < k → 0 < ell → ∀ (A : ℝ), 0 < A → ∀ ε : ℝ, 0 < ε →
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ R : ℕ in atTop,
      ∀ H : ℕ, (H : ℝ) ≤ A * Real.log (R : ℝ) → ∀ S ∈ tupleWindow H k,
        (∀ h ∈ S,
          ‖∫ z in (frequencyBox K)ᶜ,
            frequencyDifference (k - 1) (ell + 1) (primeDensity S h) (Real.log (R : ℝ))
              (singularSeries S : ℂ) z ∂(volume.prod volume)‖ ≤ ε) ∧
        (∀ h ∈ Finset.Icc 1 H \ S,
          ‖∫ z in (frequencyBox K)ᶜ,
            frequencyDifference k ell (primeDensity S h) (Real.log (R : ℝ))
              (singularSeries (insert h S) : ℂ) z ∂(volume.prod volume)‖ ≤ ε)

/-- A window tuple has the required cardinality and all shifts are bounded
by the window endpoint. -/
theorem tupleWindow_bounds {H k : ℕ} {S : Finset ℕ} (hS : S ∈ tupleWindow H k) :
    S.card = k ∧ S.sup id ≤ H ∧ ∀ h ∈ S, h ≤ H := by
  have hs : S ⊆ Finset.Icc 1 H ∧ S.card = k := Finset.mem_powersetCard.mp hS
  refine ⟨hs.2, ?_, ?_⟩
  · apply Finset.sup_le
    intro h hh
    exact (Finset.mem_Icc.mp (hs.1 hh)).2
  · intro h hh
    exact (Finset.mem_Icc.mp (hs.1 hh)).2

/-- Splitting an integrable frequency difference into a box and its
complement controls the full normalized real error. -/
theorem normalized_error_le_of_box_tail (e : ℝ) (F : ℝ × ℝ → ℂ)
    (hF : Integrable F (volume.prod volume)) (K η : ℝ) (hη : 0 ≤ η)
    (hidentity : (e : ℂ) = mellinNorm ^ 2 * ∫ z : ℝ × ℝ, F z ∂(volume.prod volume))
    (hbox : ‖∫ z in frequencyBox K, F z ∂(volume.prod volume)‖ ≤ η)
    (htail : ‖∫ z in (frequencyBox K)ᶜ, F z ∂(volume.prod volume)‖ ≤ η) :
    |e| ≤ ‖mellinNorm ^ 2‖ * (2 * η) := by
  have hsplit := integral_add_compl (measurableSet_frequencyBox K) hF
  have htotal : ‖∫ z : ℝ × ℝ, F z ∂(volume.prod volume)‖ ≤ 2 * η := by
    rw [← hsplit]
    exact (norm_add_le _ _).trans (by linarith)
  have heq := congrArg norm hidentity
  simp only [Complex.norm_real, Real.norm_eq_abs, norm_mul] at heq
  rw [heq]
  exact mul_le_mul_of_nonneg_left htotal (norm_nonneg _)

/-- The box and tail estimates imply the positive-ell logarithmic-window
local mass evaluation. -/
theorem positive_mass_of_frequency_tails (htails : MassFrequencyTails) :
    PositiveEllLogMassEvaluation := by
  intro k ell hk hell A hA ε hε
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
  obtain ⟨K, hK, htail⟩ := htails k ell hk hell A hA η hη
  have hlog : Tendsto (fun R : ℕ => Real.log (R : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hbox := hlog.eventually (mass_box_uniform k ell hell A K hA.le hK η hη)
  filter_upwards [eventually_ge_atTop 2, htail, hbox] with R hR htailR hboxR H hH S hS
  obtain ⟨hcard, hsup, hshifts⟩ := tupleWindow_bounds hS
  have hL : 0 < Real.log (R : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < R by omega))
  have hν : ∀ p, p.Prime → ‖(massDensity S p : ℂ)‖ ≤ (k : ℝ) / (p : ℝ) := by
    intro p hp
    simpa only [hcard] using massDensity_prime_norm_le S hp
  have hF := frequencyDifference_integrable k ell hell (massDensity S) k (Real.log (R : ℝ))
    (Nat.cast_nonneg k) hL (singularSeries S : ℂ) hν
  have heq := mass_error_eq_frequency_integral R k ell S hR hcard hell
  have hb := hboxR H S hH hcard hsup
  have ht := htailR H hH S hS
  exact (normalized_error_le_of_box_tail _ _ hF K η hη.le heq hb ht).trans hEη

/-- The two prime box limits and the corresponding tail estimate imply the
positive-ell logarithmic-window local prime evaluations. -/
theorem positive_prime_of_frequency_tails (htails : PrimeFrequencyTails) :
    PositiveEllLogPrimeEvaluations := by
  intro k ell hk hell A hA ε hε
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
  obtain ⟨K, hK, htail⟩ := htails k ell hk hell A hA η hη
  have hlog : Tendsto (fun R : ℕ => Real.log (R : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hboxIn := hlog.eventually (prime_box_uniform k (ell + 1) (by omega) A K hA.le hK η hη)
  have hboxOut := hlog.eventually (prime_box_uniform k ell hell A K hA.le hK η hη)
  filter_upwards [eventually_ge_atTop 2, htail, hboxIn, hboxOut]
    with R hR htailR hboxInR hboxOutR H hH S hS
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
    have ht := (htailR H hH S hS).1 h hh
    exact (normalized_error_le_of_box_tail _ _ hF K η hη.le heq hb ht).trans hEη
  · intro h hh
    have hh' := Finset.mem_sdiff.mp hh
    have hb := hboxOutR H S h hH hcard hsup (Finset.mem_Icc.mp hh'.1).2
    rw [degree_outside S hh'.2, hcard] at hb
    have hF := frequencyDifference_integrable k ell hell (primeDensity S h)
      (2 * (k : ℝ)) (Real.log (R : ℝ)) hdens hL (singularSeries (insert h S) : ℂ) (hν h)
    have heq := outside_error_eq_frequency_integral R k ell h S hR hcard hell hh'.2
    have ht := (htailR H hH S hS).2 h hh
    exact (normalized_error_le_of_box_tail _ _ hF K η hη.le heq hb ht).trans hEη

/-- Conditional `C = 0` result with the local analytic inputs reduced to the
two explicit unproved frequency-tail propositions. -/
theorem small_gap_of_SW_and_frequency_tails
    (hSW : GPY.SmallConductors.SmallConductorSiegelWalfisz)
    (hmass : MassFrequencyTails) (hprime : PrimeFrequencyTails) :
    ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ n ≥ N, Erdos5.normalizedGap n < ε :=
  small_gap_of_SW_and_positive_log_local hSW
    (positive_mass_of_frequency_tails hmass) (positive_prime_of_frequency_tails hprime)

/-- Under the same explicitly conditional inputs, the subsequential limit is
exactly zero. -/
theorem zero_subsequence_of_SW_and_frequency_tails
    (hSW : GPY.SmallConductors.SmallConductorSiegelWalfisz)
    (hmass : MassFrequencyTails) (hprime : PrimeFrequencyTails) :
    ∃ n : ℕ → ℕ, StrictMono n ∧
      Tendsto (fun i => Erdos5.normalizedGap (n i)) atTop (𝓝 0) :=
  zero_subsequence_of_cofinal_small_gaps (small_gap_of_SW_and_frequency_tails hSW hmass hprime)

#print axioms tupleWindow_bounds
#print axioms normalized_error_le_of_box_tail
#print axioms positive_mass_of_frequency_tails
#print axioms positive_prime_of_frequency_tails
#print axioms small_gap_of_SW_and_frequency_tails
#print axioms zero_subsequence_of_SW_and_frequency_tails
end GPY.MellinTails
