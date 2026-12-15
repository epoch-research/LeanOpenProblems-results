import Submission.Maynard.SixthSmoothWitness
import Submission.Maynard.GeneralShortGeometry
import Submission.Maynard.OrderedLocalDensity
import Submission.Maynard.PintzReduction
import Submission.Maynard.SharpConsequences

/-!
# 395-position consequences for consecutive primes

The shifted sixth-moment test and the generic uniform short-window theorem give
qualitative fixed-tuple DHL*(395,2), a local finite-difference property,
and a sharp `a/394` lower bound on the measure of consecutive-gap limits in
initial segments of a positive window.  The window is qualitative and
noncomputable; no unrestricted arbitrary-moving-tuple statement is claimed.
-/

open Filter Finset Set Real MeasureTheory
open scoped BigOperators Topology BoundedContinuousFunction

set_option maxRecDepth 32768

namespace Maynard.SixthConsecutive

open Maynard.GeneralConsecutive Maynard.GeneralUniform Maynard.GeneralShortGeometry
open Maynard.SimplexScale Maynard.PiecewiseTest Maynard.GrowingWheel
open Maynard.SeparatedLocal Maynard.WeightedPintz Maynard.GridGeometry
open Maynard.LimitGeometry Maynard.OrderedLocalDensity GPY.SelbergBridge

/-- A fixed 395-dimensional profile with the certified strict margin. -/
noncomputable def detectorProfile : (Fin 395 → ℝ) →ᵇ ℝ :=
  Classical.choose Maynard.SixthSmoothWitness.exists_detector_witness

theorem detectorProfile_spec :
    (∀ x, 0 ≤ detectorProfile x ∧ detectorProfile x ≤ 1) ∧
    Function.support detectorProfile ⊆ simplex 395 ∧
    unitMass 395 detectorProfile < ((1 / 4 : ℝ) - 1 / 1000000) *
      ∑ i : Fin 395, unitSliceJ 394 detectorProfile i :=
  Classical.choose_spec Maynard.SixthSmoothWitness.exists_detector_witness

/-- A positive, noncomputable window from the shifted sixth-moment witness and the
uniform outside-prime majorant. -/
noncomputable def sixthWindow : ℝ :=
  detectorWindow (1 / 1000000 : ℝ) detectorProfile

theorem sixthWindow_pos : 0 < sixthWindow :=
  detectorWindow_pos detectorProfile_spec.2.2

theorem sixthWindow_budget :
    Maynard.OutsideMainBound.outsideMainConstant 395 * sixthWindow <
      Maynard.GeneralWeightedSupply.pairFraction (1 / 1000000 : ℝ) detectorProfile :=
  detectorWindow_budget detectorProfile_spec.2.2

/-- The wheel-separated uniform consecutive-prime theorem for short
395-tuples. -/
theorem uniform_short_property : UniformShortProperty 395 sixthWindow :=
  eventually_uniform_short_separated_of_score (m := 394) (1 / 1000000 : ℝ)
    (by norm_num) (by norm_num) detectorProfile detectorProfile_spec.1
    detectorProfile_spec.2.1 detectorProfile_spec.2.2 sixthWindow sixthWindow_pos
    sixthWindow_budget

/-- Every fixed injective admissible 395-tuple has globally consecutive
prime entries in every sufficiently large dyadic range. -/
theorem eventually_fixed_tuple_consecutive (a : Fin 395 → ℕ)
    (hinj : Function.Injective a) (hadm : Admissible (Finset.univ.image a)) :
    ∀ᶠ X : ℕ in atTop, ∃ n ∈ Finset.Ioc X (2 * X), ∃ i j : Fin 395,
      a i < a j ∧ (n + a i).Prime ∧ (n + a j).Prime ∧
      ∀ r : ℕ, n + a i < r → r < n + a j → ¬ r.Prime :=
  Maynard.GeneralShortGeometry.eventually_fixed_tuple_consecutive
    sixthWindow_pos uniform_short_property a hinj hadm

/-- **Qualitative fixed-tuple DHL*(395,2).**  This is the consecutive-entry
conclusion, not Pintz's stronger quantitative almost-prime formulation. -/
theorem dhl_star_395_2 (S : Finset ℕ) (hcard : S.card = 395)
    (hadm : Admissible S) :
    ∀ N : ℕ, ∃ n ≥ N, ∃ a ∈ S, ∃ b ∈ S,
      a < b ∧ (n + a).Prime ∧ (n + b).Prime ∧
      ∀ r : ℕ, n + a < r → r < n + b → ¬ r.Prime :=
  dhl_star_of_uniform sixthWindow_pos uniform_short_property S hcard hadm

/-- Every 395 distinct positions in a sufficiently short interval have a
difference in the exact consecutive normalized-gap limit set. -/
theorem gap_local_differences (a : ℝ) (ha : a ≤ sixthWindow) :
    LocalDifferenceProperty Erdos5.limitPointSet a 395 :=
  Maynard.GeneralShortGeometry.gap_local_differences (by norm_num)
    uniform_short_property a ha

/-- For each initial segment of the certified window, the actual
consecutive-gap limit set has measure at least `a/394`. -/
theorem consecutive_gap_local_measure (a : ℝ) (ha0 : 0 ≤ a)
    (ha : a ≤ sixthWindow) :
    a ≤ (394 : ℝ) *
      (volume : Measure ℝ).real (Erdos5.limitPointSet ∩ Set.Icc 0 a) := by
  have h := local_difference_measure_sharp (S := Erdos5.limitPointSet) (η := a) (k := 395)
    isClosed_setOfPred_clusterPt ha0 (by norm_num) Maynard.PintzReduction.zero_mem_limitPointSet
    (gap_local_differences a ha)
  norm_num at h ⊢
  exact h

/-- Each positive initial segment of the window contains uncountably many
actual consecutive-gap limits. -/
theorem consecutive_gap_local_uncountable (a : ℝ) (ha0 : 0 < a)
    (ha : a ≤ sixthWindow) :
    ¬ (Erdos5.limitPointSet ∩ Set.Icc 0 a).Countable := by
  intro hc
  have hz := hc.measure_zero (volume : Measure ℝ)
  have hmeasure := consecutive_gap_local_measure a ha0.le ha
  simp only [measureReal_def, hz, ENNReal.toReal_zero, mul_zero] at hmeasure
  linarith

/-- One of the first 394 positive multiples of `sixthWindow / 394` is
an actual normalized consecutive-gap limit. -/
theorem consecutive_gap_grid_point :
    ∃ j : ℕ, 1 ≤ j ∧ j < 395 ∧
      (j : ℝ) * (sixthWindow / 394) ∈ Erdos5.limitPointSet := by
  apply Maynard.SharpConsequences.some_small_multiple_mem_of_local
    (gap_local_differences sixthWindow le_rfl)
    (sixthWindow / 394) (by have := sixthWindow_pos; positivity)
  norm_num
  linarith

/-- A positive initial interval of exact consecutive-gap limits can be chosen
within this new window. -/
theorem initial_interval_within_sixthWindow :
    ∃ c : ℝ, 0 < c ∧ c ≤ sixthWindow ∧ Set.Icc 0 c ⊆ Erdos5.limitPointSet := by
  obtain ⟨c, hc, hsubset⟩ := initial_interval_of_local_differences
    Erdos5.limitPointSet isClosed_setOfPred_clusterPt
    Maynard.PintzReduction.zero_mem_limitPointSet sixthWindow_pos
    (gap_local_differences sixthWindow le_rfl)
  refine ⟨min c sixthWindow, lt_min hc sixthWindow_pos, min_le_right _ _, ?_⟩
  intro x hx
  exact hsubset ⟨hx.1, hx.2.trans (min_le_left _ _)⟩

/-- Subsequence form in the specification's exact `log n` normalization. -/
theorem initial_subsequences_within_sixthWindow :
    ∃ c : ℝ, 0 < c ∧ c ≤ sixthWindow ∧ ∀ C : ℝ, 0 ≤ C → C ≤ c →
      ∃ n : ℕ → ℕ, StrictMono n ∧
        Tendsto (fun i => Erdos5.normalizedGap (n i)) atTop (𝓝 C) := by
  obtain ⟨c, hc, hcw, hsubset⟩ := initial_interval_within_sixthWindow
  refine ⟨c, hc, hcw, ?_⟩
  intro C hC hCc
  have hcluster : MapClusterPt C atTop Erdos5.normalizedGap := hsubset ⟨hC, hCc⟩
  obtain ⟨n, hn, hlim⟩ := hcluster.tendsto_subseq
  exact ⟨n, hn, by simpa only [Function.comp_def] using hlim⟩

#print axioms sixthWindow_pos
#print axioms uniform_short_property
#print axioms dhl_star_395_2
#print axioms gap_local_differences
#print axioms consecutive_gap_local_measure
#print axioms consecutive_gap_grid_point
#print axioms initial_subsequences_within_sixthWindow

end Maynard.SixthConsecutive
