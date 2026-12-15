import Submission.Maynard.SixthSimplex
import Submission.Maynard.ScaledSmoothWitness

/-!
# A smooth 395-dimensional Maynard witness

The generic smoothing construction converges to the shifted sixth-moment step
profile.  Dominated convergence preserves both its positive mass and every
strict score below the certified rational bound.
-/

open Filter Finset Set MeasureTheory
open scoped Topology BigOperators ENNReal BoundedContinuousFunction

set_option maxRecDepth 32768
set_option maxHeartbeats 0

namespace Maynard.SixthSmoothWitness

open Maynard.SimplexTest Maynard.SimplexScale Maynard.PiecewiseTest
open Maynard.ScaledSmoothWitness Maynard.FunctionalContinuity

/-- Smoothing preserves the strict 395-dimensional detector margin. -/
theorem eventually_smooth_detector_margin :
    ∀ᶠ n : ℕ in atTop,
      unitMass 395 (smoothF n 395 465) < ((1 / 4 : ℝ) - 1 / 1000000) *
        ∑ i : Fin 395, unitSliceJ 394 (smoothF n 395 465) i := by
  have hcont (n : ℕ) : Continuous (smoothF n 395 465) :=
    (smoothF_contDiff n 395 465 0).continuous
  have hb (n : ℕ) (x : Fin 395 → ℝ) := smoothF_bounds n 395 465 x
  have hae := ae_tendsto_smoothF (k := 395) (T := 465) (by norm_num)
  have hm := tendsto_unitMass (fun n => smoothF n 395 465)
    (Maynard.ScaledSimplex.F 395 465) hcont hb hae
  have hs : Tendsto (fun n : ℕ => ∑ i : Fin 395, unitSliceJ 394 (smoothF n 395 465) i)
      atTop (𝓝 (∑ i : Fin 395, unitSliceJ 394 (Maynard.ScaledSimplex.F 395 465) i)) := by
    exact tendsto_finsetSum Finset.univ (fun i hi =>
      tendsto_unitSliceJ i (fun n => smoothF n 395 465)
        (Maynard.ScaledSimplex.F 395 465) hcont hb hae)
  exact hm.eventually_lt (hs.const_mul ((1 / 4 : ℝ) - 1 / 1000000))
    Maynard.SixthSimplex.step_detector_margin

/-- Every score strictly below the certified step score is eventually
attained by the smooth approximants, whose masses are strictly positive. -/
theorem eventually_smooth_score_gt {a : ℝ} (ha : a < 3691729882 / 922734375) :
    ∀ᶠ n : ℕ in atTop,
      0 < unitMass 395 (smoothF n 395 465) ∧
      a < (∑ i : Fin 395, unitSliceJ 394 (smoothF n 395 465) i) /
        unitMass 395 (smoothF n 395 465) := by
  have hcont (n : ℕ) : Continuous (smoothF n 395 465) :=
    (smoothF_contDiff n 395 465 0).continuous
  have hb (n : ℕ) (x : Fin 395 → ℝ) := smoothF_bounds n 395 465 x
  have hae := ae_tendsto_smoothF (k := 395) (T := 465) (by norm_num)
  have hm := tendsto_unitMass (fun n => smoothF n 395 465)
    (Maynard.ScaledSimplex.F 395 465) hcont hb hae
  have hs : Tendsto (fun n : ℕ => ∑ i : Fin 395, unitSliceJ 394 (smoothF n 395 465) i)
      atTop (𝓝 (∑ i : Fin 395, unitSliceJ 394 (Maynard.ScaledSimplex.F 395 465) i)) := by
    exact tendsto_finsetSum Finset.univ (fun i hi =>
      tendsto_unitSliceJ i (fun n => smoothF n 395 465)
        (Maynard.ScaledSimplex.F 395 465) hcont hb hae)
  have hmass := hm.eventually_const_lt Maynard.SixthSimplex.step_mass_pos
  have hstep : a * unitMass 395 (Maynard.ScaledSimplex.F 395 465) <
      ∑ i : Fin 395, unitSliceJ 394 (Maynard.ScaledSimplex.F 395 465) i :=
    (lt_div_iff₀ Maynard.SixthSimplex.step_mass_pos).mp
      (ha.trans_le Maynard.SixthSimplex.step_score_lower)
  have hmargin := (hm.const_mul a).eventually_lt hs hstep
  filter_upwards [hmass, hmargin] with n hmass' hmargin'
  exact ⟨hmass', (lt_div_iff₀ hmass').mpr hmargin'⟩

/-- Every smaller score is achieved by a globally smooth compactly supported
unit-simplex test. -/
theorem exists_smooth_unit_simplex_score {a : ℝ} (ha : a < 3691729882 / 922734375) :
    ∃ f : (Fin 395 → ℝ) → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) f ∧ HasCompactSupport f ∧
      tsupport f ⊆ simplex 395 ∧ (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧
      0 < unitMass 395 f ∧
      a < (∑ i : Fin 395, unitSliceJ 394 f i) / unitMass 395 f := by
  obtain ⟨n, hn⟩ := (eventually_smooth_score_gt ha).exists
  have hsupp : tsupport (smoothF n 395 465) ⊆ simplex 395 :=
    closure_minimal (support_smoothF_subset_simplex (by norm_num) n)
      (Maynard.SmoothWitness.closed_simplex 395)
  have hcompact : HasCompactSupport (smoothF n 395 465) := by
    change IsCompact (tsupport (smoothF n 395 465))
    exact (Maynard.SmoothIntegration.compact_cube 395).of_isClosed_subset
      (isClosed_tsupport _) (hsupp.trans (simplex_subset_cube 395))
  exact ⟨smoothF n 395 465, smoothF_contDiff n 395 465 (⊤ : ℕ∞), hcompact,
    hsupp, smoothF_bounds n 395 465, hn.1, hn.2⟩

/-- A bounded continuous unit-simplex witness for the unconditional
395-dimensional Maynard detector. -/
theorem exists_detector_witness :
    ∃ F : (Fin 395 → ℝ) →ᵇ ℝ,
      (∀ x, 0 ≤ F x ∧ F x ≤ 1) ∧
      Function.support F ⊆ simplex 395 ∧
      unitMass 395 F < ((1 / 4 : ℝ) - 1 / 1000000) *
        ∑ i : Fin 395, unitSliceJ 394 F i := by
  obtain ⟨n, hn⟩ := eventually_smooth_detector_margin.exists
  let f := smoothF n 395 465
  have hnorm : ∀ x, ‖f x‖ ≤ 1 := by
    intro x
    rw [Real.norm_eq_abs, abs_of_nonneg (smoothF_bounds n 395 465 x).1]
    exact (smoothF_bounds n 395 465 x).2
  let G : (Fin 395 → ℝ) →ᵇ ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup f
      (smoothF_contDiff n 395 465 (⊤ : ℕ∞)).continuous 1 hnorm
  have hcoe : (⇑G : (Fin 395 → ℝ) → ℝ) = f := rfl
  refine ⟨G, ?_, ?_, ?_⟩
  · intro x
    rw [hcoe]
    exact smoothF_bounds n 395 465 x
  · rw [hcoe]
    exact support_smoothF_subset_simplex (by norm_num) n
  · simpa only [hcoe] using hn

#print axioms eventually_smooth_detector_margin
#print axioms eventually_smooth_score_gt
#print axioms exists_smooth_unit_simplex_score
#print axioms exists_detector_witness

end Maynard.SixthSmoothWitness
