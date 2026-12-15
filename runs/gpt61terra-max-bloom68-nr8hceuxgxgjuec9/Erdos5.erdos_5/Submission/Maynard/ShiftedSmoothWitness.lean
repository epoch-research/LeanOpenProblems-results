import Submission.Maynard.ShiftedSimplex
import Submission.Maynard.ScaledSmoothWitness

/-!
# A smooth 422-dimensional Maynard witness

The generic smoothing construction converges to the shifted fourth-moment step
profile.  Dominated convergence preserves both its positive mass and every
strict score below the certified rational bound.
-/

open Filter Finset Set MeasureTheory
open scoped Topology BigOperators ENNReal BoundedContinuousFunction

set_option maxRecDepth 32768
set_option maxHeartbeats 0

namespace Maynard.ShiftedSmoothWitness

open Maynard.SimplexTest Maynard.SimplexScale Maynard.PiecewiseTest
open Maynard.ScaledSmoothWitness Maynard.FunctionalContinuity

/-- Smoothing preserves the strict 422-dimensional detector margin. -/
theorem eventually_smooth_detector_margin :
    ∀ᶠ n : ℕ in atTop,
      unitMass 422 (smoothF n 422 488) < ((1 / 4 : ℝ) - 1 / 1000000) *
        ∑ i : Fin 422, unitSliceJ 421 (smoothF n 422 488) i := by
  have hcont (n : ℕ) : Continuous (smoothF n 422 488) :=
    (smoothF_contDiff n 422 488 0).continuous
  have hb (n : ℕ) (x : Fin 422 → ℝ) := smoothF_bounds n 422 488 x
  have hae := ae_tendsto_smoothF (k := 422) (T := 488) (by norm_num)
  have hm := tendsto_unitMass (fun n => smoothF n 422 488)
    (Maynard.ScaledSimplex.F 422 488) hcont hb hae
  have hs : Tendsto (fun n : ℕ => ∑ i : Fin 422, unitSliceJ 421 (smoothF n 422 488) i)
      atTop (𝓝 (∑ i : Fin 422, unitSliceJ 421 (Maynard.ScaledSimplex.F 422 488) i)) := by
    exact tendsto_finsetSum Finset.univ (fun i hi =>
      tendsto_unitSliceJ i (fun n => smoothF n 422 488)
        (Maynard.ScaledSimplex.F 422 488) hcont hb hae)
  exact hm.eventually_lt (hs.const_mul ((1 / 4 : ℝ) - 1 / 1000000))
    Maynard.ShiftedSimplex.step_detector_margin

/-- Every score strictly below the certified step score is eventually
attained by the smooth approximants, whose masses are strictly positive. -/
theorem eventually_smooth_score_gt {a : ℝ} (ha : a < 9683933409 / 2420937500) :
    ∀ᶠ n : ℕ in atTop,
      0 < unitMass 422 (smoothF n 422 488) ∧
      a < (∑ i : Fin 422, unitSliceJ 421 (smoothF n 422 488) i) /
        unitMass 422 (smoothF n 422 488) := by
  have hcont (n : ℕ) : Continuous (smoothF n 422 488) :=
    (smoothF_contDiff n 422 488 0).continuous
  have hb (n : ℕ) (x : Fin 422 → ℝ) := smoothF_bounds n 422 488 x
  have hae := ae_tendsto_smoothF (k := 422) (T := 488) (by norm_num)
  have hm := tendsto_unitMass (fun n => smoothF n 422 488)
    (Maynard.ScaledSimplex.F 422 488) hcont hb hae
  have hs : Tendsto (fun n : ℕ => ∑ i : Fin 422, unitSliceJ 421 (smoothF n 422 488) i)
      atTop (𝓝 (∑ i : Fin 422, unitSliceJ 421 (Maynard.ScaledSimplex.F 422 488) i)) := by
    exact tendsto_finsetSum Finset.univ (fun i hi =>
      tendsto_unitSliceJ i (fun n => smoothF n 422 488)
        (Maynard.ScaledSimplex.F 422 488) hcont hb hae)
  have hmass := hm.eventually_const_lt Maynard.ShiftedSimplex.step_mass_pos
  have hstep : a * unitMass 422 (Maynard.ScaledSimplex.F 422 488) <
      ∑ i : Fin 422, unitSliceJ 421 (Maynard.ScaledSimplex.F 422 488) i :=
    (lt_div_iff₀ Maynard.ShiftedSimplex.step_mass_pos).mp
      (ha.trans_le Maynard.ShiftedSimplex.step_score_lower)
  have hmargin := (hm.const_mul a).eventually_lt hs hstep
  filter_upwards [hmass, hmargin] with n hmass' hmargin'
  exact ⟨hmass', (lt_div_iff₀ hmass').mpr hmargin'⟩

/-- Every smaller score is achieved by a globally smooth compactly supported
unit-simplex test. -/
theorem exists_smooth_unit_simplex_score {a : ℝ} (ha : a < 9683933409 / 2420937500) :
    ∃ f : (Fin 422 → ℝ) → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) f ∧ HasCompactSupport f ∧
      tsupport f ⊆ simplex 422 ∧ (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧
      0 < unitMass 422 f ∧
      a < (∑ i : Fin 422, unitSliceJ 421 f i) / unitMass 422 f := by
  obtain ⟨n, hn⟩ := (eventually_smooth_score_gt ha).exists
  have hsupp : tsupport (smoothF n 422 488) ⊆ simplex 422 :=
    closure_minimal (support_smoothF_subset_simplex (by norm_num) n)
      (Maynard.SmoothWitness.closed_simplex 422)
  have hcompact : HasCompactSupport (smoothF n 422 488) := by
    change IsCompact (tsupport (smoothF n 422 488))
    exact (Maynard.SmoothIntegration.compact_cube 422).of_isClosed_subset
      (isClosed_tsupport _) (hsupp.trans (simplex_subset_cube 422))
  exact ⟨smoothF n 422 488, smoothF_contDiff n 422 488 (⊤ : ℕ∞), hcompact,
    hsupp, smoothF_bounds n 422 488, hn.1, hn.2⟩

/-- A bounded continuous unit-simplex witness for the unconditional
422-dimensional Maynard detector. -/
theorem exists_detector_witness :
    ∃ F : (Fin 422 → ℝ) →ᵇ ℝ,
      (∀ x, 0 ≤ F x ∧ F x ≤ 1) ∧
      Function.support F ⊆ simplex 422 ∧
      unitMass 422 F < ((1 / 4 : ℝ) - 1 / 1000000) *
        ∑ i : Fin 422, unitSliceJ 421 F i := by
  obtain ⟨n, hn⟩ := eventually_smooth_detector_margin.exists
  let f := smoothF n 422 488
  have hnorm : ∀ x, ‖f x‖ ≤ 1 := by
    intro x
    rw [Real.norm_eq_abs, abs_of_nonneg (smoothF_bounds n 422 488 x).1]
    exact (smoothF_bounds n 422 488 x).2
  let G : (Fin 422 → ℝ) →ᵇ ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup f
      (smoothF_contDiff n 422 488 (⊤ : ℕ∞)).continuous 1 hnorm
  have hcoe : (⇑G : (Fin 422 → ℝ) → ℝ) = f := rfl
  refine ⟨G, ?_, ?_, ?_⟩
  · intro x
    rw [hcoe]
    exact smoothF_bounds n 422 488 x
  · rw [hcoe]
    exact support_smoothF_subset_simplex (by norm_num) n
  · simpa only [hcoe] using hn

#print axioms eventually_smooth_detector_margin
#print axioms eventually_smooth_score_gt
#print axioms exists_smooth_unit_simplex_score
#print axioms exists_detector_witness

end Maynard.ShiftedSmoothWitness
