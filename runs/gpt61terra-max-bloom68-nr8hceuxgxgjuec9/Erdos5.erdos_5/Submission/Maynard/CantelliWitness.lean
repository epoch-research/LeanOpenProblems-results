import Submission.Maynard.ProfileVariance
import Submission.Maynard.Cantelli
import Submission.Maynard.SmoothWitness

/-!
# A sharper explicit Maynard variational witness

Using the exact variance of the same seven-step profile, the one-sided Cantelli inequality gives a sufficiently strong good-slice probability already in
1,476 dimensions.  Smoothing the step profile yields a bounded continuous
simplex test with a strict positive detector margin at `δ = 1/200`.
-/

open Filter Finset Set MeasureTheory ProbabilityTheory
open scoped Topology BigOperators ENNReal BoundedContinuousFunction

set_option maxRecDepth 32768

namespace Maynard.CantelliWitness

open Maynard.VariationalStep Maynard.ProfileMeasure Maynard.ProfileVariance
open Maynard.SharpConcentration Maynard.ProductDensity Maynard.SimplexTest
open Maynard.SimplexScale Maynard.PiecewiseTest Maynard.SmoothSimplex
open Maynard.SmoothIntegration

/-- The good slice region for the sharpened dimension. -/
def good : Set (Fin 1475 → ℝ) :=
  {x | (∑ i, x i) ≤ (1476 : ℝ) - 127 / 5}

theorem measurable_good : MeasurableSet good :=
  measurableSet_le (measurable_sum 1475) measurable_const

/-- The exact variance certifies this rational lower bound for the good
region's product probability. -/
theorem good_probability :
    (10331 / 12500 : ℝ) ≤
      (Measure.pi (fun _ : Fin 1475 => law)).real good := by
  have h := Maynard.Cantelli.product_good_probability_of_variance law (fun t : ℝ => t) law_memLp
    (109 / 127) (1174208 / 241935) (1476 - 127 / 5)
    law_mean (le_of_eq law_variance) 1475 (by norm_num)
  have hnum : (10331 / 12500 : ℝ) ≤
      ((1476 : ℝ) - 127 / 5 - (1475 : ℝ) * (109 / 127)) ^ 2 /
        ((1475 : ℝ) * (1174208 / 241935) +
          ((1476 : ℝ) - 127 / 5 - (1475 : ℝ) * (109 / 127)) ^ 2) := by
    norm_num
  exact hnum.trans h

theorem slice_sq_on_good (x : Fin 1475 → ℝ) (hx : x ∈ good) :
    slice 1475 x ^ 2 = (7 / 5 : ℝ) ^ 2 * productSq 1475 x := by
  have hcut : (127 / 5 : ℝ) ≤ (1476 : ℝ) - ∑ i, x i := by
    change (∑ i, x i) ≤ (1476 : ℝ) - 127 / 5 at hx
    linarith
  rw [slice_formula]
  norm_num only [Nat.cast_ofNat]
  rw [truncated_full hcut, mul_pow]
  simp only [productSq, Finset.prod_pow]
  norm_num

theorem good_integral_le_J :
    (7 / 5 : ℝ) ^ 2 * (∫ x in good, productSq 1475 x) ≤ J 1475 := by
  have hpart := integral_mono_measure (μ := (volume : Measure (Fin 1475 → ℝ)).restrict good)
    (ν := (volume : Measure (Fin 1475 → ℝ))) Measure.restrict_le_self
    (Filter.Eventually.of_forall fun x => sq_nonneg (slice 1475 x))
    (integrable_slice_sq 1475)
  change (∫ x in good, slice 1475 x ^ 2) ≤ J 1475 at hpart
  have heq : (∫ x in good, slice 1475 x ^ 2) =
      (7 / 5 : ℝ) ^ 2 * (∫ x in good, productSq 1475 x) := by
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurable_good
    intro x hx
    exact slice_sq_on_good x hx
  rwa [heq] at hpart

theorem good_product_integral_lower :
    (10331 / 12500 : ℝ) * (127 / 320 : ℝ) ^ 1475 ≤
      ∫ x in good, productSq 1475 x := by
  let z : ℝ := ∫ x in good, productSq 1475 x
  have hprob : (10331 / 12500 : ℝ) ≤ (320 / 127 : ℝ) ^ 1475 * z := by
    have heq := product_law_real_eq 1475 good measurable_good
    change (Measure.pi (fun _ : Fin 1475 => law)).real good =
      (320 / 127 : ℝ) ^ 1475 * z at heq
    rw [← heq]
    exact good_probability
  have hcancel : (127 / 320 : ℝ) ^ 1475 * (320 / 127 : ℝ) ^ 1475 = 1 := by
    rw [← mul_pow]
    norm_num
  calc
    (10331 / 12500 : ℝ) * (127 / 320 : ℝ) ^ 1475 ≤
        (127 / 320 : ℝ) ^ 1475 * ((320 / 127 : ℝ) ^ 1475 * z) := by
      have h := mul_le_mul_of_nonneg_left hprob
        (show 0 ≤ (127 / 320 : ℝ) ^ 1475 by positivity)
      simpa only [mul_comm (10331 / 12500 : ℝ)] using h
    _ = z := by rw [← mul_assoc, hcancel, one_mul]

theorem J_lower :
    (7 / 5 : ℝ) ^ 2 * (10331 / 12500 : ℝ) * (127 / 320 : ℝ) ^ 1475 ≤ J 1475 := by
  have h := mul_le_mul_of_nonneg_left good_product_integral_lower
    (show 0 ≤ (7 / 5 : ℝ) ^ 2 by positivity)
  have h' : (7 / 5 : ℝ) ^ 2 * (10331 / 12500 : ℝ) * (127 / 320 : ℝ) ^ 1475 ≤
      (7 / 5 : ℝ) ^ 2 * (∫ x in good, productSq 1475 x) := by
    simpa only [mul_assoc] using h
  exact h'.trans good_integral_le_J

/-- Certified unscaled score; the rational is greater than `200/49`. -/
theorem unscaled_score_lower :
    (8099504 / 1984375 : ℝ) ≤ J 1475 / I 1476 := by
  apply (le_div_iff₀ (I_pos 1476)).2
  have hr : 0 ≤ (8099504 / 1984375 : ℝ) := by norm_num
  have hp : (127 / 320 : ℝ) ^ 1476 =
      (127 / 320 : ℝ) * (127 / 320 : ℝ) ^ 1475 := by
    change (127 / 320 : ℝ) ^ (1475 + 1) = _
    rw [pow_succ]
    ring
  calc
    (8099504 / 1984375 : ℝ) * I 1476 ≤
        (8099504 / 1984375 : ℝ) * (127 / 320 : ℝ) ^ 1476 :=
      mul_le_mul_of_nonneg_left (I_le 1476) hr
    _ = (7 / 5 : ℝ) ^ 2 * (10331 / 12500 : ℝ) * (127 / 320 : ℝ) ^ 1475 := by
      rw [hp]
      ring_nf
    _ ≤ J 1475 := J_lower

/-- The same score bound for the unit-simplex step profile. -/
theorem step_score_lower :
    (8099504 / 1984375 : ℝ) ≤
      (∑ i : Fin 1476, unitSliceJ 1475 (F 1476) i) / unitMass 1476 (F 1476) := by
  have hi : unitMass 1476 (F 1476) = mass 1476 :=
    (mass_eq_integral_cube (k := 1476) (by norm_num)).symm
  have hj (i : Fin 1476) : unitSliceJ 1475 (F 1476) i = JAt 1475 i :=
    (JAt_eq_integral_cube 1475 i).symm
  simp_rw [hi, hj]
  rw [scaled_quotient_eq 1475]
  exact unscaled_score_lower

theorem step_mass_pos : 0 < unitMass 1476 (F 1476) := by
  rw [show unitMass 1476 (F 1476) = mass 1476 from
    (mass_eq_integral_cube (k := 1476) (by norm_num)).symm]
  exact mass_pos (by norm_num)

/-- The step-profile detector has a strict margin at `1/4 - 1/200`. -/
theorem step_detector_margin :
    unitMass 1476 (F 1476) < ((1 / 4 : ℝ) - 1 / 200) *
      ∑ i : Fin 1476, unitSliceJ 1475 (F 1476) i := by
  have hraw : (8099504 / 1984375 : ℝ) * unitMass 1476 (F 1476) ≤
      ∑ i : Fin 1476, unitSliceJ 1475 (F 1476) i :=
    (le_div_iff₀ step_mass_pos).mp step_score_lower
  have hpos := step_mass_pos
  nlinarith

/-- Smoothing preserves the strict detector margin. -/
theorem eventually_smooth_detector_margin :
    ∀ᶠ n : ℕ in atTop,
      unitMass 1476 (smoothF n 1476) < ((1 / 4 : ℝ) - 1 / 200) *
        ∑ i : Fin 1476, unitSliceJ 1475 (smoothF n 1476) i := by
  have hm := tendsto_unitMass_smooth (k := 1476) (by norm_num)
  have hs : Tendsto (fun n : ℕ => ∑ i : Fin 1476, unitSliceJ 1475 (smoothF n 1476) i)
      atTop (𝓝 (∑ i : Fin 1476, unitSliceJ 1475 (F 1476) i)) := by
    exact tendsto_finset_sum Finset.univ (fun i hi => tendsto_unitSliceJ_smooth 1475 i)
  exact hm.eventually_lt (hs.const_mul ((1 / 4 : ℝ) - 1 / 200)) step_detector_margin

/-- A bounded continuous 1,476-dimensional test satisfying the verified
Maynard detector's exact hypotheses. -/
theorem exists_detector_witness :
    ∃ F : (Fin 1476 → ℝ) →ᵇ ℝ,
      (∀ x, 0 ≤ F x ∧ F x ≤ 1) ∧
      Function.support F ⊆ simplex 1476 ∧
      unitMass 1476 F < ((1 / 4 : ℝ) - 1 / 200) *
        ∑ i : Fin 1476, unitSliceJ 1475 F i := by
  obtain ⟨n, hn⟩ := eventually_smooth_detector_margin.exists
  let f := smoothF n 1476
  have hnorm : ∀ x, ‖f x‖ ≤ 1 := by
    intro x
    rw [Real.norm_eq_abs, abs_of_nonneg (smoothF_bounds n 1476 x).1]
    exact smoothF_le_one n 1476 x
  let G : (Fin 1476 → ℝ) →ᵇ ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup f
      (smoothF_contDiff n 1476 (⊤ : ℕ∞)).continuous 1 hnorm
  have hcoe : (⇑G : (Fin 1476 → ℝ) → ℝ) = f := rfl
  refine ⟨G, ?_, ?_, ?_⟩
  · intro x
    rw [hcoe]
    exact ⟨(smoothF_bounds n 1476 x).1, smoothF_le_one n 1476 x⟩
  · rw [hcoe]
    exact support_smoothF_subset_simplex (by norm_num) n
  · simpa only [hcoe] using hn

#print axioms good_probability
#print axioms unscaled_score_lower
#print axioms step_detector_margin
#print axioms eventually_smooth_detector_margin
#print axioms exists_detector_witness

end Maynard.CantelliWitness
