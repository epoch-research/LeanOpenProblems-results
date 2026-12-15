import Submission.Maynard.ShiftedSmoothWitness
import Submission.Maynard.GeneralShortGeometry
import Submission.Maynard.OrderedLocalDensity
import Submission.Maynard.PintzReduction
import Submission.Maynard.SharpConsequences

/-!
# 422-position consequences for consecutive primes

The shifted fourth-moment test and the generic uniform short-window theorem give
qualitative fixed-tuple DHL*(422,2), a local finite-difference property,
and a sharp `a/421` lower bound on the measure of consecutive-gap limits in
initial segments of a positive window.  The window is qualitative and
noncomputable; no unrestricted arbitrary-moving-tuple statement is claimed.
-/

open Filter Finset Set Real MeasureTheory
open scoped BigOperators Topology BoundedContinuousFunction

set_option maxRecDepth 32768

namespace Maynard.ShiftedConsecutive

open Maynard.GeneralConsecutive Maynard.GeneralUniform Maynard.GeneralShortGeometry
open Maynard.SimplexScale Maynard.PiecewiseTest Maynard.GrowingWheel
open Maynard.SeparatedLocal Maynard.WeightedPintz Maynard.GridGeometry
open Maynard.LimitGeometry Maynard.OrderedLocalDensity GPY.SelbergBridge

/-- A fixed 422-dimensional profile with the certified strict margin. -/
noncomputable def detectorProfile : (Fin 422 → ℝ) →ᵇ ℝ :=
  Classical.choose Maynard.ShiftedSmoothWitness.exists_detector_witness

theorem detectorProfile_spec :
    (∀ x, 0 ≤ detectorProfile x ∧ detectorProfile x ≤ 1) ∧
    Function.support detectorProfile ⊆ simplex 422 ∧
    unitMass 422 detectorProfile < ((1 / 4 : ℝ) - 1 / 1000000) *
      ∑ i : Fin 422, unitSliceJ 421 detectorProfile i :=
  Classical.choose_spec Maynard.ShiftedSmoothWitness.exists_detector_witness

/-- A positive, noncomputable window from the shifted fourth-moment witness and the
uniform outside-prime majorant. -/
noncomputable def shiftedWindow : ℝ :=
  detectorWindow (1 / 1000000 : ℝ) detectorProfile

theorem shiftedWindow_pos : 0 < shiftedWindow :=
  detectorWindow_pos detectorProfile_spec.2.2

theorem shiftedWindow_budget :
    Maynard.OutsideMainBound.outsideMainConstant 422 * shiftedWindow <
      Maynard.GeneralWeightedSupply.pairFraction (1 / 1000000 : ℝ) detectorProfile :=
  detectorWindow_budget detectorProfile_spec.2.2

/-- The wheel-separated uniform consecutive-prime theorem for short
422-tuples. -/
theorem uniform_short_property : UniformShortProperty 422 shiftedWindow :=
  eventually_uniform_short_separated_of_score (m := 421) (1 / 1000000 : ℝ)
    (by norm_num) (by norm_num) detectorProfile detectorProfile_spec.1
    detectorProfile_spec.2.1 detectorProfile_spec.2.2 shiftedWindow shiftedWindow_pos
    shiftedWindow_budget

/-- Every fixed injective admissible 422-tuple has globally consecutive
prime entries in every sufficiently large dyadic range. -/
theorem eventually_fixed_tuple_consecutive (a : Fin 422 → ℕ)
    (hinj : Function.Injective a) (hadm : Admissible (Finset.univ.image a)) :
    ∀ᶠ X : ℕ in atTop, ∃ n ∈ Finset.Ioc X (2 * X), ∃ i j : Fin 422,
      a i < a j ∧ (n + a i).Prime ∧ (n + a j).Prime ∧
      ∀ r : ℕ, n + a i < r → r < n + a j → ¬ r.Prime :=
  Maynard.GeneralShortGeometry.eventually_fixed_tuple_consecutive
    shiftedWindow_pos uniform_short_property a hinj hadm

/-- **Qualitative fixed-tuple DHL*(422,2).**  This is the consecutive-entry
conclusion, not Pintz's stronger quantitative almost-prime formulation. -/
theorem dhl_star_422_2 (S : Finset ℕ) (hcard : S.card = 422)
    (hadm : Admissible S) :
    ∀ N : ℕ, ∃ n ≥ N, ∃ a ∈ S, ∃ b ∈ S,
      a < b ∧ (n + a).Prime ∧ (n + b).Prime ∧
      ∀ r : ℕ, n + a < r → r < n + b → ¬ r.Prime :=
  dhl_star_of_uniform shiftedWindow_pos uniform_short_property S hcard hadm

/-- Every 422 distinct positions in a sufficiently short interval have a
difference in the exact consecutive normalized-gap limit set. -/
theorem gap_local_differences (a : ℝ) (ha : a ≤ shiftedWindow) :
    LocalDifferenceProperty Erdos5.limitPointSet a 422 :=
  Maynard.GeneralShortGeometry.gap_local_differences (by norm_num)
    uniform_short_property a ha

/-- For each initial segment of the certified window, the actual
consecutive-gap limit set has measure at least `a/421`. -/
theorem consecutive_gap_local_measure (a : ℝ) (ha0 : 0 ≤ a)
    (ha : a ≤ shiftedWindow) :
    a ≤ (421 : ℝ) *
      (volume : Measure ℝ).real (Erdos5.limitPointSet ∩ Set.Icc 0 a) := by
  have h := local_difference_measure_sharp (S := Erdos5.limitPointSet) (η := a) (k := 422)
    isClosed_setOfPred_clusterPt ha0 (by norm_num) Maynard.PintzReduction.zero_mem_limitPointSet
    (gap_local_differences a ha)
  norm_num at h ⊢
  exact h

/-- Each positive initial segment of the window contains uncountably many
actual consecutive-gap limits. -/
theorem consecutive_gap_local_uncountable (a : ℝ) (ha0 : 0 < a)
    (ha : a ≤ shiftedWindow) :
    ¬ (Erdos5.limitPointSet ∩ Set.Icc 0 a).Countable := by
  intro hc
  have hz := hc.measure_zero (volume : Measure ℝ)
  have hmeasure := consecutive_gap_local_measure a ha0.le ha
  simp only [measureReal_def, hz, ENNReal.toReal_zero, mul_zero] at hmeasure
  linarith

/-- One of the first 421 positive multiples of `shiftedWindow / 421` is
an actual normalized consecutive-gap limit. -/
theorem consecutive_gap_grid_point :
    ∃ j : ℕ, 1 ≤ j ∧ j < 422 ∧
      (j : ℝ) * (shiftedWindow / 421) ∈ Erdos5.limitPointSet := by
  apply Maynard.SharpConsequences.some_small_multiple_mem_of_local
    (gap_local_differences shiftedWindow le_rfl)
    (shiftedWindow / 421) (by have := shiftedWindow_pos; positivity)
  norm_num
  linarith

/-- A positive initial interval of exact consecutive-gap limits can be chosen
within this new window. -/
theorem initial_interval_within_shiftedWindow :
    ∃ c : ℝ, 0 < c ∧ c ≤ shiftedWindow ∧ Set.Icc 0 c ⊆ Erdos5.limitPointSet := by
  obtain ⟨c, hc, hsubset⟩ := initial_interval_of_local_differences
    Erdos5.limitPointSet isClosed_setOfPred_clusterPt
    Maynard.PintzReduction.zero_mem_limitPointSet shiftedWindow_pos
    (gap_local_differences shiftedWindow le_rfl)
  refine ⟨min c shiftedWindow, lt_min hc shiftedWindow_pos, min_le_right _ _, ?_⟩
  intro x hx
  exact hsubset ⟨hx.1, hx.2.trans (min_le_left _ _)⟩

/-- Subsequence form in the specification's exact `log n` normalization. -/
theorem initial_subsequences_within_shiftedWindow :
    ∃ c : ℝ, 0 < c ∧ c ≤ shiftedWindow ∧ ∀ C : ℝ, 0 ≤ C → C ≤ c →
      ∃ n : ℕ → ℕ, StrictMono n ∧
        Tendsto (fun i => Erdos5.normalizedGap (n i)) atTop (𝓝 C) := by
  obtain ⟨c, hc, hcw, hsubset⟩ := initial_interval_within_shiftedWindow
  refine ⟨c, hc, hcw, ?_⟩
  intro C hC hCc
  have hcluster : MapClusterPt C atTop Erdos5.normalizedGap := hsubset ⟨hC, hCc⟩
  obtain ⟨n, hn, hlim⟩ := hcluster.tendsto_subseq
  exact ⟨n, hn, by simpa only [Function.comp_def] using hlim⟩

#print axioms shiftedWindow_pos
#print axioms uniform_short_property
#print axioms dhl_star_422_2
#print axioms gap_local_differences
#print axioms consecutive_gap_local_measure
#print axioms consecutive_gap_grid_point
#print axioms initial_subsequences_within_shiftedWindow

end Maynard.ShiftedConsecutive
