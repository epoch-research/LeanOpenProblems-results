import Submission.AgentAK_LimSummability

/-!
# A good slope for the near-critical construction

The first-moment series is proved finite in `AgentAK_LimSummability`.
Markov and Borel--Cantelli then supply one slope with all sufficiently
large stages retaining at least half of their raw points.
-/

open Filter MeasureTheory
open scoped ENNReal
open AgentAK

namespace AgentAKLim

/-- The true bad-stage probabilities are summable, by the already checked
first-moment estimate and Markov's inequality. -/
theorem realLog_bad_stage_probabilities_summable :
    (∑' n, slopeMeasure (badStage realLogTower (n+realLogProofStart))) ≠ ∞ := by
  have hle (n : ℕ) : slopeMeasure (badStage realLogTower (n+realLogProofStart)) ≤
      (∫⁻ α, twiceConflictCount realLogTower (n+realLogProofStart) α ∂slopeMeasure) /
        (limPopulation (n+realLogProofStart) : ℝ≥0∞) := by
    have hsubset : badStage realLogTower (n+realLogProofStart) ⊆
        {α | (limPopulation (n+realLogProofStart) : ℝ≥0∞) ≤
          twiceConflictCount realLogTower (n+realLogProofStart) α} := by
      intro α hα
      have hpop := realLogProofStart_spec (n+realLogProofStart) (by omega) α
      have hb : (realLogTower α (n+realLogProofStart)).card <
          2*(AgentP.conflictPairs (realLogTower α) (n+realLogProofStart)).card := hα
      have hn : limPopulation (n+realLogProofStart) ≤
          2*(AgentP.conflictPairs (realLogTower α) (n+realLogProofStart)).card := by omega
      change (limPopulation (n+realLogProofStart) : ℝ≥0∞) ≤
        ((2*(AgentP.conflictPairs (realLogTower α) (n+realLogProofStart)).card : ℕ) : ℝ≥0∞)
      exact_mod_cast hn
    have hpositive : (limPopulation (n+realLogProofStart) : ℝ≥0∞) ≠ 0 := by
      have hn : limPopulation (n+realLogProofStart) ≠ 0 := by
        rw [limPopulation_eq_pow]
        exact Nat.ne_of_gt (pow_pos (by omega) _)
      exact_mod_cast hn
    calc
      _ ≤ slopeMeasure {α | (limPopulation (n+realLogProofStart) : ℝ≥0∞) ≤
          twiceConflictCount realLogTower (n+realLogProofStart) α} := measure_mono hsubset
      _ ≤ _ := meas_ge_le_lintegral_div (aemeasurable_towerConflictCount _) hpositive (by simp)
  have hh := ENNReal.tsum_le_tsum hle
  exact ne_of_lt (lt_of_le_of_lt hh (lt_top_iff_ne_top.mpr realLog_first_moment_summable))

/-- Almost every single common slope has only finitely many bad stages.
The events are not assumed to be independent. -/
theorem ae_realLog_eventually_small_conflicts :
    ∀ᵐ α ∂slopeMeasure, ∀ᶠ i : ℕ in atTop,
      2*(AgentP.conflictPairs (realLogTower α) i).card ≤ (realLogTower α i).card :=
  ae_eventually_small_conflicts slopeMeasure realLogTower realLogProofStart
    realLog_bad_stage_probabilities_summable

#print axioms realLog_bad_stage_probabilities_summable
#print axioms ae_realLog_eventually_small_conflicts

end AgentAKLim
