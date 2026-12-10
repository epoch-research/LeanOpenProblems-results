import Submission.HN.RepairCircle

/-! # Equivalent bounded-ball tests

Bounds need only hold for area-almost every point. These lemmas check the
integrability needed for using a zero real Bochner integral as a certificate.
-/

namespace HN.Repair
open Metric Set MeasureTheory Smoothing
open scoped ENNReal

lemma ae_bounds_circ {w : Plane → ℝ} (hm : Measurable w) (hb : ∀ᵐ x ∂volume, w x ∈ Icc 0 1)
    (R : ℝ) : ∀ᵐ x ∂volume, circ w R x ∈ Icc 0 1 := by
  filter_upwards [ae_angle_bounds hm hb R] with x hx
  rw [circ_eq_angle]
  refine ⟨integral_nonneg_of_ae (hx.mono fun _ h ↦ h.1), (le_abs_self _).trans ?_⟩
  have hnorm : ∀ᵐ t ∂angleMeasure, ‖w (x + circleMap 0 R t)‖ ≤ 1 := by
    filter_upwards [hx] with t ht
    simpa only [Real.norm_of_nonneg ht.1] using ht.2
  simpa using norm_integral_le_of_norm_le_const (μ := angleMeasure) hnorm

lemma ae_bounds_product {w : Plane → ℝ} (hm : Measurable w) (hb : ∀ᵐ x ∂volume, w x ∈ Icc 0 1) :
    ∀ᵐ x ∂volume, w x * circ w 1 x ∈ Icc 0 1 := by
  filter_upwards [hb, ae_bounds_circ hm hb 1] with x hx hcx
  exact ⟨mul_nonneg hx.1 hcx.1, (mul_le_mul_of_nonneg_right hx.2 hcx.1).trans (by simpa using hcx.2)⟩

private lemma integral_test {w : Plane → ℝ} (hm : Measurable w) (hb : ∀ᵐ x ∂volume, w x ∈ Icc 0 1)
    (A : Set Plane) (hA : volume A ≠ ∞) :
    (∫ x in A, w x * circ w 1 x) = 0 ↔ ∀ᵐ x ∂volume.restrict A, w x * circ w 1 x = 0 := by
  let : IsFiniteMeasure (volume.restrict A) := isFiniteMeasure_restrict.mpr hA
  have ha := ae_restrict_of_ae (s := A) (ae_bounds_product hm hb)
  apply integral_eq_zero_iff_of_nonneg_ae (ha.mono fun _ h ↦ h.1)
  apply Integrable.of_bound (hm.mul (measurable_circ hm 1)).aestronglyMeasurable 1
  filter_upwards [ha] with x hx
  change ‖w x * circ w 1 x‖ ≤ 1
  simpa only [Real.norm_of_nonneg hx.1] using hx.2

/-- It suffices to test an exhaustion by the integer-radius open balls at zero. -/
lemma zero_defect_of_integral_ball_nat {w : Plane → ℝ} (hm : Measurable w)
    (hb : ∀ᵐ x ∂volume, w x ∈ Icc 0 1)
    (hz : ∀ n : ℕ, (∫ x in ball (0 : Plane) (n : ℝ), w x * circ w 1 x) = 0) :
    ∀ᵐ x ∂volume, w x * circ w 1 x = 0 := by
  have he (n : ℕ) := (integral_test hm hb _ measure_ball_lt_top.ne).mp (hz n)
  have h := (ae_restrict_iUnion_iff (μ := volume) (fun n : ℕ ↦ ball (0 : Plane) (n : ℝ)) _).mpr he
  simpa only [iUnion_ball_nat, Measure.restrict_univ] using h

lemma zero_defect_iff_integral_ball {w : Plane → ℝ} (hm : Measurable w)
    (hb : ∀ᵐ x ∂volume, w x ∈ Icc 0 1) : (∀ᵐ x ∂volume, w x * circ w 1 x = 0) ↔
    ∀ (x : Plane) (r : ℝ), (∫ p in ball x r, w p * circ w 1 p) = 0 :=
  ⟨fun h x r ↦ (integral_test hm hb (ball x r) measure_ball_lt_top.ne).mpr (ae_restrict_of_ae h),
   fun h ↦ zero_defect_of_integral_ball_nat hm hb (fun n ↦ h 0 (n : ℝ))⟩

lemma zero_defect_iff_integral_closedBall {w : Plane → ℝ} (hm : Measurable w)
    (hb : ∀ᵐ x ∂volume, w x ∈ Icc 0 1) : (∀ᵐ x ∂volume, w x * circ w 1 x = 0) ↔
    ∀ (x : Plane) (r : ℝ), (∫ p in closedBall x r, w p * circ w 1 p) = 0 := by
  refine ⟨fun h x r ↦ (integral_test hm hb (closedBall x r) measure_closedBall_lt_top.ne).mpr (ae_restrict_of_ae h), ?_⟩
  intro h
  have he (n : ℕ) := (integral_test hm hb _ measure_closedBall_lt_top.ne).mp (h 0 (n : ℝ))
  have h' := (ae_restrict_iUnion_iff (μ := volume) (fun n : ℕ ↦ closedBall (0 : Plane) (n : ℝ)) _).mpr he
  simpa only [iUnion_closedBall_nat, Measure.restrict_univ] using h'

/-- A zero sum is interchangeable with componentwise zero in the nonnegative defect. -/
lemma component_zero_of_sum_zero {w : Ink → Plane → ℝ} (hm : ∀ i, Measurable (w i))
    (hb : ∀ i, ∀ᵐ x ∂volume, w i x ∈ Icc 0 1)
    (hz : ∀ᵐ x ∂volume, ∑ i, w i x * circ (w i) 1 x = 0) :
    ∀ i, ∀ᵐ x ∂volume, w i x * circ (w i) 1 x = 0 := by
  intro i
  filter_upwards [ae_all_iff.mpr (fun j ↦ ae_bounds_product (hm j) (hb j)), hz] with x hx hx'
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ (hx j).1)).mp hx' i (Finset.mem_univ _)

end HN.Repair
