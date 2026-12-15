import Submission.AgentAK_Deletion
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# An actual first-moment / Borel--Cantelli handoff

All statements in this file are theorems, not probability axioms.  They
reduce an all-scale `3/8` witness to a specified summable first-moment
estimate for the *actual* finite-stage conflict graph.  No independence of
stages is required.  We do not assert this estimate for a particular random
prime-log family in this file.
-/

open Filter Asymptotics MeasureTheory
open scoped ENNReal

namespace AgentAK

set_option linter.unusedSectionVars false

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- The bad event for stage `i`: more than half the raw stage is charged
by the finite conflict edges. -/
def badStage (raw : Ω → ℕ → Finset ℕ) (i : ℕ) : Set Ω :=
  {ω | (raw ω i).card < 2 * (AgentP.conflictPairs (raw ω) i).card}

/-- The extended-nonnegative random variable counted by Markov. -/
noncomputable def twiceConflictCount (raw : Ω → ℕ → Finset ℕ)
    (i : ℕ) (ω : Ω) : ℝ≥0∞ :=
  ((2 * (AgentP.conflictPairs (raw ω) i).card : ℕ) : ℝ≥0∞)

/-- A summable sequence of bad-event probabilities implies that almost
every parameter has only finitely many bad stages, even when the events
are completely dependent. No measurability of the individual sets is
needed for this first Borel--Cantelli statement. -/
theorem ae_eventually_small_conflicts (raw : Ω → ℕ → Finset ℕ) (start : ℕ)
    (hsum : (∑' n, μ (badStage raw (n+start))) ≠ ∞) :
    ∀ᵐ ω ∂μ, ∀ᶠ i : ℕ in atTop,
      2 * (AgentP.conflictPairs (raw ω) i).card ≤ (raw ω i).card := by
  have ha := MeasureTheory.ae_eventually_notMem (μ := μ)
    (s := fun n => badStage raw (n+start)) hsum
  filter_upwards [ha] with ω hω
  obtain ⟨k, hk⟩ := eventually_atTop.mp hω
  apply eventually_atTop.mpr
  refine ⟨k+start, ?_⟩
  intro i hi
  have hid : (i-start)+start = i := Nat.sub_add_cancel (by omega)
  have hi' : k ≤ i-start := by omega
  have hn := hk (i-start) hi'
  rw [hid] at hn
  exact Nat.le_of_not_gt hn

/-- Concrete Markov + Borel--Cantelli.  The unproved, model-specific input
is summability of the normalized expected number of twice the conflict
edges.  The raw lower population is deterministic and need only hold on the
tail. -/
theorem ae_eventually_small_conflicts_of_first_moment
    (raw : Ω → ℕ → Finset ℕ) (start : ℕ)
    (hpop : ∀ ω i, start ≤ i → threeEighthsPopulation i ≤ (raw ω i).card)
    (hmeas : ∀ n, AEMeasurable (twiceConflictCount raw (n+start)) μ)
    (hfirst : (∑' n,
      (∫⁻ ω, twiceConflictCount raw (n+start) ω ∂μ) /
        (threeEighthsPopulation (n+start) : ℝ≥0∞)) ≠ ∞) :
    ∀ᵐ ω ∂μ, ∀ᶠ i : ℕ in atTop,
      2 * (AgentP.conflictPairs (raw ω) i).card ≤ (raw ω i).card := by
  apply ae_eventually_small_conflicts μ raw start
  have hle (n : ℕ) : μ (badStage raw (n+start)) ≤
      (∫⁻ ω, twiceConflictCount raw (n+start) ω ∂μ) /
        (threeEighthsPopulation (n+start) : ℝ≥0∞) := by
    have hsubset : badStage raw (n+start) ⊆
        {ω | (threeEighthsPopulation (n+start) : ℝ≥0∞) ≤
          twiceConflictCount raw (n+start) ω} := by
      intro ω hω
      have hpop' := hpop ω (n+start) (by omega)
      have hb : (raw ω (n+start)).card <
          2 * (AgentP.conflictPairs (raw ω) (n+start)).card := hω
      have hh : threeEighthsPopulation (n+start) ≤
          2 * (AgentP.conflictPairs (raw ω) (n+start)).card := by omega
      change (threeEighthsPopulation (n+start) : ℝ≥0∞) ≤
        ((2 * (AgentP.conflictPairs (raw ω) (n+start)).card : ℕ) : ℝ≥0∞)
      exact_mod_cast hh
    have hpositive : (threeEighthsPopulation (n+start) : ℝ≥0∞) ≠ 0 := by
      have hn : threeEighthsPopulation (n+start) ≠ 0 := by
        unfold threeEighthsPopulation
        exact Nat.ne_of_gt (pow_pos (by omega) _)
      exact_mod_cast hn
    calc
      _ ≤ μ {ω | (threeEighthsPopulation (n+start) : ℝ≥0∞) ≤
          twiceConflictCount raw (n+start) ω} := measure_mono hsubset
      _ ≤ _ := meas_ge_le_lintegral_div (hmeas n) hpositive (by simp)
  have ht := ENNReal.tsum_le_tsum hle
  exact ne_of_lt (lt_of_le_of_lt ht (lt_top_iff_ne_top.mpr hfirst))

/-- Almost every good parameter produces a *single* global Sidon set with
the `3/8` bound at every sufficiently large cutoff.  In particular this
conclusion is not just a separate finite-stage statement. -/
theorem ae_threeEighths_of_summable_bad_stages
    (raw : Ω → ℕ → Finset ℕ) (start : ℕ)
    (hsid : ∀ ω i, IsSidon (raw ω i : Set ℕ))
    (hcat : ∀ ω, StageCategories (raw ω))
    (hbound : ∀ ω i x, x ∈ raw ω i → 1 ≤ x ∧ x ≤ threeEighthsCutoff i)
    (hpop : ∀ ω i, start ≤ i → threeEighthsPopulation i ≤ (raw ω i).card)
    (hsum : (∑' n, μ (badStage raw (n+start))) ≠ ∞) :
    ∀ᵐ ω ∂μ, (deletedUnion (raw ω)).Infinite ∧
      IsSidon (deletedUnion (raw ω)) ∧
      (fun N : ℕ => (N : ℝ)^((3 : ℝ)/8)) =O[atTop]
        Erdos39AgentA.counting (deletedUnion (raw ω)) := by
  have ha := ae_eventually_small_conflicts μ raw start hsum
  filter_upwards [ha] with ω hω
  obtain ⟨k, hk⟩ := eventually_atTop.mp hω
  let s := max start k
  have hresult := deletedUnion_threeEighths (raw ω) s
    (hsid ω) (hcat ω) (hbound ω)
    (by intro i hi; exact hpop ω i ((le_max_left _ _).trans hi))
    (by intro i hi; exact hk i ((le_max_right _ _).trans hi))
  exact ⟨hresult.1, hresult.2.1,
    cubic_eighths_to_bigO _ _ hresult.2.2⟩

/-- First-moment version with the arithmetic assumptions exposed as such. -/
theorem ae_threeEighths_of_first_moment
    (raw : Ω → ℕ → Finset ℕ) (start : ℕ)
    (hsid : ∀ ω i, IsSidon (raw ω i : Set ℕ))
    (hcat : ∀ ω, StageCategories (raw ω))
    (hbound : ∀ ω i x, x ∈ raw ω i → 1 ≤ x ∧ x ≤ threeEighthsCutoff i)
    (hpop : ∀ ω i, start ≤ i → threeEighthsPopulation i ≤ (raw ω i).card)
    (hmeas : ∀ n, AEMeasurable (twiceConflictCount raw (n+start)) μ)
    (hfirst : (∑' n,
      (∫⁻ ω, twiceConflictCount raw (n+start) ω ∂μ) /
        (threeEighthsPopulation (n+start) : ℝ≥0∞)) ≠ ∞) :
    ∀ᵐ ω ∂μ, (deletedUnion (raw ω)).Infinite ∧
      IsSidon (deletedUnion (raw ω)) ∧
      (fun N : ℕ => (N : ℝ)^((3 : ℝ)/8)) =O[atTop]
        Erdos39AgentA.counting (deletedUnion (raw ω)) := by
  have hle (n : ℕ) : μ (badStage raw (n+start)) ≤
      (∫⁻ ω, twiceConflictCount raw (n+start) ω ∂μ) /
        (threeEighthsPopulation (n+start) : ℝ≥0∞) := by
    have hsubset : badStage raw (n+start) ⊆
        {ω | (threeEighthsPopulation (n+start) : ℝ≥0∞) ≤
          twiceConflictCount raw (n+start) ω} := by
      intro ω hω
      have hp := hpop ω (n+start) (by omega)
      have hb : (raw ω (n+start)).card <
          2 * (AgentP.conflictPairs (raw ω) (n+start)).card := hω
      have hh : threeEighthsPopulation (n+start) ≤
          2 * (AgentP.conflictPairs (raw ω) (n+start)).card := by omega
      change (threeEighthsPopulation (n+start) : ℝ≥0∞) ≤
        ((2 * (AgentP.conflictPairs (raw ω) (n+start)).card : ℕ) : ℝ≥0∞)
      exact_mod_cast hh
    have hpositive : (threeEighthsPopulation (n+start) : ℝ≥0∞) ≠ 0 := by
      have hn : threeEighthsPopulation (n+start) ≠ 0 := by
        unfold threeEighthsPopulation
        exact Nat.ne_of_gt (pow_pos (by omega) _)
      exact_mod_cast hn
    exact (measure_mono hsubset).trans
      (meas_ge_le_lintegral_div (hmeas n) hpositive (by simp))
  have hsum : (∑' n, μ (badStage raw (n+start))) ≠ ∞ :=
    ne_of_lt (lt_of_le_of_lt (ENNReal.tsum_le_tsum hle) (lt_top_iff_ne_top.mpr hfirst))
  exact ae_threeEighths_of_summable_bad_stages μ raw start hsid hcat hbound hpop hsum

/-- The previous almost-everywhere conclusion really has a parameter, since
`μ` is a probability measure. -/
theorem exists_threeEighths_of_first_moment
    (raw : Ω → ℕ → Finset ℕ) (start : ℕ)
    (hsid : ∀ ω i, IsSidon (raw ω i : Set ℕ))
    (hcat : ∀ ω, StageCategories (raw ω))
    (hbound : ∀ ω i x, x ∈ raw ω i → 1 ≤ x ∧ x ≤ threeEighthsCutoff i)
    (hpop : ∀ ω i, start ≤ i → threeEighthsPopulation i ≤ (raw ω i).card)
    (hmeas : ∀ n, AEMeasurable (twiceConflictCount raw (n+start)) μ)
    (hfirst : (∑' n,
      (∫⁻ ω, twiceConflictCount raw (n+start) ω ∂μ) /
        (threeEighthsPopulation (n+start) : ℝ≥0∞)) ≠ ∞) :
    ∃ A : Set ℕ, A.Infinite ∧ IsSidon A ∧
      (fun N : ℕ => (N : ℝ)^((3 : ℝ)/8)) =O[atTop]
        Erdos39AgentA.counting A := by
  obtain ⟨ω, hω⟩ := (ae_threeEighths_of_first_moment μ raw start
    hsid hcat hbound hpop hmeas hfirst).exists
  exact ⟨deletedUnion (raw ω), hω⟩

#print axioms ae_eventually_small_conflicts
#print axioms ae_eventually_small_conflicts_of_first_moment
#print axioms ae_threeEighths_of_summable_bad_stages
#print axioms ae_threeEighths_of_first_moment
#print axioms exists_threeEighths_of_first_moment

end AgentAK
