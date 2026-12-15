import Submission.GPY.SmallGaps
import Submission.PositiveGap.SharpFinal
import Submission.Westzynthius

/-!
# Proven endpoints for Erdős Problem 5

The GPY result proves the specification's subsequential assertion at `C = 0`.
The positive-gap result proves it for some `C ∈ (0, 1]`.  Westzynthius gives
unbounded gaps along a subsequence.  These results do not settle either the
universal assertion in `Erdos5.erdos_5` or its negation.
-/

open Filter
open scoped Topology

namespace Erdos5

/-- The `C = 0` instance of the exact subsequence statement. -/
theorem erdos_5_zero :
    ∃ n : ℕ → ℕ, StrictMono n ∧
      Tendsto (fun i => normalizedGap (n i)) atTop (𝓝 0) :=
  GPY.SmallGaps.zero_subsequence

/-- A strictly positive witness, at most one, for the exact statement. -/
theorem erdos_5_exists_positive_le_one :
    ∃ C : ℝ, 0 < C ∧ C ≤ 1 ∧ ∃ n : ℕ → ℕ, StrictMono n ∧
      Tendsto (fun i => normalizedGap (n i)) atTop (𝓝 C) :=
  PositiveGap.SharpFinal.exists_positive_limit_spec_le_one

/-- Zero is a finite limit point in the set defined by the specification. -/
theorem zero_mem_limitPointSet : (0 : ℝ) ∈ limitPointSet := by
  obtain ⟨n, hn, hlim⟩ := erdos_5_zero
  have hlim' : Tendsto (normalizedGap ∘ n) atTop (𝓝 (0 : ℝ)) := by
    simpa only [Function.comp_def] using hlim
  exact hlim'.mapClusterPt.of_comp hn.tendsto_atTop

/-- The specification's finite limit-point set also contains a positive point
in `(0, 1]`. -/
theorem exists_positive_mem_limitPointSet_le_one :
    ∃ C : ℝ, 0 < C ∧ C ≤ 1 ∧ C ∈ limitPointSet := by
  obtain ⟨C, hC, hC1, n, hn, hlim⟩ := erdos_5_exists_positive_le_one
  refine ⟨C, hC, hC1, ?_⟩
  have hlim' : Tendsto (normalizedGap ∘ n) atTop (𝓝 C) := by
    simpa only [Function.comp_def] using hlim
  exact hlim'.mapClusterPt.of_comp hn.tendsto_atTop

end Erdos5
