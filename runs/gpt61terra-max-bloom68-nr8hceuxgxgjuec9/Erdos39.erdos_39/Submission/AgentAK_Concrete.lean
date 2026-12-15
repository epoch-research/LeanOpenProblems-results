import Submission.AgentAK_Probability
import Submission.AgentAK_RealStages
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.MeasureTheory.Function.Floor

/-!
# The concrete all-scale reduction for a common real-log slope

All structural and population hypotheses in `AgentAK_Probability` are now
verified for one concrete prime-log model, using Chebyshev prime counts.
The remaining input is explicitly the summability of the bad-stage
probabilities (or a corresponding first-moment estimate); that input is
not proved here.  Consequently this file does **not** establish an
unconditional exponent greater than `1/3`.
-/

open Filter Asymptotics MeasureTheory
open scoped ENNReal

namespace AgentAK

/-- The fixed slope interval has length `1/64`. -/
def slopeInterval : Set ℝ := Set.Icc ((1 : ℝ)/64) ((1 : ℝ)/32)

abbrev Slope := slopeInterval

/-- Uniform probability on the concrete slope interval. -/
noncomputable def slopeMeasure : Measure Slope :=
  (64 : ℝ≥0∞) • Measure.comap (Subtype.val : Slope → ℝ) volume

instance slopeMeasure_probability : IsProbabilityMeasure slopeMeasure where
  measure_univ := by
    rw [slopeMeasure, Measure.smul_apply, smul_eq_mul,
      comap_subtype_coe_apply (show MeasurableSet slopeInterval from measurableSet_Icc),
      Set.image_univ, Subtype.range_val]
    rw [show slopeInterval = Set.Icc ((1 : ℝ)/64) ((1 : ℝ)/32) from rfl, Real.volume_Icc]
    have hdiff : ((1 : ℝ)/32 - (1 : ℝ)/64) = (1 : ℝ)/64 := by norm_num
    rw [hdiff, ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 64)]
    norm_num
    exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)

/-- Parameterized raw tower.  The same slope is reused for every level. -/
noncomputable def realLogTower (α : Slope) : ℕ → Finset ℕ := realLogStages α.1

/-- A concrete finite starting index supplied by Chebyshev's theorem. -/
noncomputable def realLogStart : ℕ := Classical.choose (eventually_atTop.mp realLogStage_population)

lemma realLogStart_spec : ∀ i ≥ realLogStart, ∀ α : Slope,
    threeEighthsPopulation i ≤ (realLogTower α i).card := by
  intro i hi α
  exact Classical.choose_spec (eventually_atTop.mp realLogStage_population) i hi α.1 α.2.1 α.2.2

theorem realLogTower_sidon_stages (α : Slope) (i : ℕ) :
    IsSidon (realLogTower α i : Set ℕ) :=
  realLogStage_sidon α.1 i α.2.1 α.2.2

theorem realLogTower_categories (α : Slope) : StageCategories (realLogTower α) :=
  realLogStages_categories α.1

theorem realLogTower_bound (α : Slope) (i x : ℕ) (hx : x ∈ realLogTower α i) :
    1 ≤ x ∧ x ≤ threeEighthsCutoff i := realLogStage_bound α.1 i x hx

/-- The actual concrete filtered set, from a single common slope. -/
noncomputable def realLogDeletedSet (α : Slope) : Set ℕ := deletedUnion (realLogTower α)

/-- Sidonicity of the concrete filtered set is unconditional. -/
theorem realLogDeletedSet_sidon (α : Slope) : IsSidon (realLogDeletedSet α) := by
  apply AgentP.conflictDeletion_global_sidon
  · exact realLogTower_sidon_stages α
  · exact realLogTower_categories α

/-- Every retained stage remains nonempty, and the marker condition makes
these survivors distinct across stages. Thus the concrete set is infinite
without any collision-count hypothesis. -/
theorem realLogDeletedSet_infinite (α : Slope) : (realLogDeletedSet α).Infinite := by
  apply AgentP.conflictDeletion_infinite_of_nonempty_tail (realLogTower α) realLogStart
    (realLogTower_categories α)
  intro i
  have hpop := realLogStart_spec (i+realLogStart) (by omega) α
  have hpos : 0 < threeEighthsPopulation (i+realLogStart) := by
    unfold threeEighthsPopulation
    positivity
  exact Finset.card_pos.mp (lt_of_lt_of_le hpos hpop)

/-- An unconditional single infinite Sidon set, with no claimed positive
power density beyond the previously known constructions. -/
theorem realLogDeletedSet_infinite_sidon (α : Slope) :
    (realLogDeletedSet α).Infinite ∧ IsSidon (realLogDeletedSet α) :=
  ⟨realLogDeletedSet_infinite α, realLogDeletedSet_sidon α⟩

/-- At any fixed good slope, an eventual actual-conflict estimate gives the
explicit all-cutoff `3/8` bound for the particular filtered set.  The
conflict estimate is the only extra hypothesis. -/
theorem realLogDeletedSet_of_eventual_conflicts (α : Slope)
    (hgood : ∀ᶠ i : ℕ in atTop,
      2 * (AgentP.conflictPairs (realLogTower α) i).card ≤ (realLogTower α i).card) :
    (realLogDeletedSet α).Infinite ∧ IsSidon (realLogDeletedSet α) ∧
      (fun N : ℕ => (N : ℝ)^((3 : ℝ)/8)) =O[atTop]
        Erdos39AgentA.counting (realLogDeletedSet α) := by
  obtain ⟨k, hk⟩ := eventually_atTop.mp hgood
  let start := max realLogStart k
  have h := deletedUnion_threeEighths (realLogTower α) start
    (realLogTower_sidon_stages α) (realLogTower_categories α)
    (realLogTower_bound α)
    (by intro i hi; exact realLogStart_spec i ((le_max_left _ _).trans hi) α)
    (by intro i hi; exact hk i ((le_max_right _ _).trans hi))
  exact ⟨h.1, h.2.1, cubic_eighths_to_bigO _ _ h.2.2⟩

/-- An actual first Borel--Cantelli reduction for the *uniform* real-log
slope.  All combinatorial, prime-counting, and all-scale interpolation
hypotheses have been discharged.  The displayed sum is the sole remaining
model-specific assumption. -/
theorem realLog_threeEighths_of_summable_bad_stages
    (hsum : (∑' n, slopeMeasure (badStage realLogTower (n+realLogStart))) ≠ ∞) :
    ∃ α : Slope, (realLogDeletedSet α).Infinite ∧ IsSidon (realLogDeletedSet α) ∧
      (fun N : ℕ => (N : ℝ)^((3 : ℝ)/8)) =O[atTop]
        Erdos39AgentA.counting (realLogDeletedSet α) := by
  have h := ae_threeEighths_of_summable_bad_stages slopeMeasure realLogTower realLogStart
    realLogTower_sidon_stages realLogTower_categories realLogTower_bound
    (by intro α i hi; exact realLogStart_spec i hi α) hsum
  exact h.exists

/-- The same remaining bad-event estimate would imply an infinite Sidon
set in the original counting notation at the fixed exponent `3/8`. -/
theorem exists_threeEighths_from_realLog_estimate
    (hsum : (∑' n, slopeMeasure (badStage realLogTower (n+realLogStart))) ≠ ∞) :
    ∃ A : Set ℕ, A.Infinite ∧ IsSidon A ∧
      (fun N : ℕ => (N : ℝ)^((3 : ℝ)/8)) =O[atTop]
        (fun N => (((Set.Icc 1 N) ∩ A).ncard : ℝ)) := by
  obtain ⟨α, hi, hs, hb⟩ := realLog_threeEighths_of_summable_bad_stages hsum
  exact ⟨realLogDeletedSet α, hi, hs, hb⟩

#print axioms slopeMeasure_probability
#print axioms realLogStart_spec
#print axioms realLogTower_sidon_stages
#print axioms realLogTower_categories
#print axioms realLogDeletedSet_sidon
#print axioms realLogDeletedSet_infinite
#print axioms realLogDeletedSet_infinite_sidon
#print axioms realLogDeletedSet_of_eventual_conflicts
#print axioms realLog_threeEighths_of_summable_bad_stages
#print axioms exists_threeEighths_from_realLog_estimate

end AgentAK
