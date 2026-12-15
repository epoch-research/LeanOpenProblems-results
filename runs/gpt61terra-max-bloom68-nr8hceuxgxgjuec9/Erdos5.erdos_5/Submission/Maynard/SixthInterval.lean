import Submission.Maynard.SixthGrid
import Submission.Maynard.OrderedLocalDensity
import Submission.Maynard.SharpConsequences

/-!
# Quantitative support on an initial interval

The quantitative support has the same short-window finite-difference property
as the ordinary set of normalized consecutive-gap limits.  Its closedness and
inclusion of zero therefore give a positive initial interval.  Every point in
that interval has a universal `c N / (1 + log N)^K` lower count in every
neighborhood on a cofinal set of scales.  The scales may depend on the point
and the neighborhood; neither positive density nor all nonnegative limits is
claimed.
-/

open Filter Finset Set Real MeasureTheory
open scoped Topology

set_option maxRecDepth 32768

namespace Maynard.SixthInterval

open Maynard.SixthSupport Maynard.SixthGrid Maynard.QuantitativeCount
open Maynard.SixthConsecutive Maynard.GridGeometry Maynard.LimitGeometry
open Maynard.OrderedLocalDensity GPY.ScaleBounds

/-- Every 395 distinct points in an initial segment of the certified window
have a difference in the fixed-constant quantitative support. -/
theorem quantitative_local_differences (a : ℝ) (ha : a ≤ sixthWindow) :
    LocalDifferenceProperty quantitativeGapSet a 395 :=
  local_differences_of_grid isClosed_quantitativeGapSet ha quantitative_gap_grid_property

/-- The quantitative support has measure at least `a / 394` in each initial
segment `[0,a]` of the certified window. -/
theorem quantitative_local_measure (a : ℝ) (ha0 : 0 ≤ a)
    (ha : a ≤ sixthWindow) :
    a ≤ (394 : ℝ) *
      (volume : Measure ℝ).real (quantitativeGapSet ∩ Set.Icc 0 a) := by
  have h := local_difference_measure_sharp (S := quantitativeGapSet) (η := a) (k := 395)
    isClosed_quantitativeGapSet ha0 (by norm_num) zero_mem_quantitativeGapSet
    (quantitative_local_differences a ha)
  norm_num at h ⊢
  exact h

/-- Every positive initial segment of the window contains uncountably many
points of the quantitative support. -/
theorem quantitative_local_uncountable (a : ℝ) (ha0 : 0 < a)
    (ha : a ≤ sixthWindow) :
    ¬ (quantitativeGapSet ∩ Set.Icc 0 a).Countable := by
  intro hc
  have hz := hc.measure_zero (volume : Measure ℝ)
  have hmeasure := quantitative_local_measure a ha0.le ha
  simp only [measureReal_def, hz, ENNReal.toReal_zero, mul_zero] at hmeasure
  linarith

/-- The quantitative support contains a positive initial interval, with its
endpoint chosen inside the certified short window. -/
theorem quantitative_initial_interval :
    ∃ c : ℝ, 0 < c ∧ c ≤ sixthWindow ∧ Set.Icc 0 c ⊆ quantitativeGapSet := by
  obtain ⟨c, hc, hsubset⟩ := initial_interval_of_local_differences
    quantitativeGapSet isClosed_quantitativeGapSet zero_mem_quantitativeGapSet
    sixthWindow_pos (quantitative_local_differences sixthWindow le_rfl)
  refine ⟨min c sixthWindow, lt_min hc sixthWindow_pos, min_le_right _ _, ?_⟩
  intro x hx
  exact hsubset ⟨hx.1, hx.2.trans (min_le_left _ _)⟩

/-- For every center in one positive initial interval and every positive
radius, the number of exact normalized consecutive-gap indices up to `N`
inside the neighborhood is at least a fixed universal logarithmic-power
bound on a cofinal set of scales. -/
theorem initial_interval_quantitative_counts :
    ∃ c : ℝ, 0 < c ∧ c ≤ sixthWindow ∧
      ∀ C : ℝ, 0 ≤ C → C ≤ c → ∀ ε : ℝ, 0 < ε →
        ∃ᶠ N : ℕ in atTop,
          supportConstant * (N : ℝ) / logScale N ^ countExponent 395 ≤
            ((neighborhoodHits N C ε).card : ℝ) := by
  obtain ⟨c, hc, hcw, hsubset⟩ := quantitative_initial_interval
  exact ⟨c, hc, hcw, fun C hC hCc => hsubset ⟨hC, hCc⟩⟩

/-- The same interval consists of actual limits of subsequences of the exact
sequence `primeGap n / Real.log n`. -/
theorem initial_interval_exact_subsequences :
    ∃ c : ℝ, 0 < c ∧ c ≤ sixthWindow ∧ ∀ C : ℝ, 0 ≤ C → C ≤ c →
      ∃ n : ℕ → ℕ, StrictMono n ∧
        Tendsto (fun i => Erdos5.normalizedGap (n i)) atTop (𝓝 C) := by
  obtain ⟨c, hc, hcw, hsubset⟩ := quantitative_initial_interval
  refine ⟨c, hc, hcw, ?_⟩
  intro C hC hCc
  have hcluster : MapClusterPt C atTop Erdos5.normalizedGap :=
    quantitativeGapSet_subset_limitPointSet (hsubset ⟨hC, hCc⟩)
  obtain ⟨n, hn, hlim⟩ := hcluster.tendsto_subseq
  exact ⟨n, hn, by simpa only [Function.comp_def] using hlim⟩

#print axioms quantitative_local_differences
#print axioms quantitative_local_measure
#print axioms quantitative_local_uncountable
#print axioms quantitative_initial_interval
#print axioms initial_interval_quantitative_counts
#print axioms initial_interval_exact_subsequences

end Maynard.SixthInterval
