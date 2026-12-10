import Submission.HN.RepairMass
import Submission.HN.SmoothingCircle

/-! # From zero circular defect to all unit directions

The bounds on the Borel representative are required only almost everywhere
in area. Fubini transfers them to the angular observations at almost every
center; the convention for a non-integrable Bochner integral causes no problem.
For almost every direction the two offset sets are area-a.e. disjoint. Disk
mass is continuous in the *center*, so the resulting inequality holds for all
directions, including the endpoint of the angular integration interval.
-/

namespace HN.Repair
open Metric Set Filter MeasureTheory Real Smoothing
open scoped Topology ENNReal

lemma ae_angular_mem {A : Set Plane} (hm : MeasurableSet A) (ha : ∀ᵐ x ∂volume, x ∈ A)
    (R : ℝ) : ∀ᵐ x ∂volume, ∀ᵐ t ∂angleMeasure, x + circleMap 0 R t ∈ A := by
  apply (Measure.ae_ae_comm ?_).mpr
  · exact .of_forall fun t ↦ (measurePreserving_add_right volume (circleMap 0 R t)).quasiMeasurePreserving.ae ha
  · exact hm.preimage (measurable_fst.add ((continuous_circleMap 0 R).measurable.comp measurable_snd))

lemma ae_angle_bounds {w : Plane → ℝ} (hm : Measurable w)
    (hb : ∀ᵐ x ∂volume, w x ∈ Icc 0 1) (R : ℝ) :
    ∀ᵐ x ∂volume, ∀ᵐ t ∂angleMeasure, w (x + circleMap 0 R t) ∈ Icc 0 1 :=
  ae_angular_mem (hm measurableSet_Icc) hb R

private lemma integrable_angular_of_bounds {w : Plane → ℝ} (hm : Measurable w) (R : ℝ) (x : Plane)
    (hb : ∀ᵐ t ∂angleMeasure, w (x + circleMap 0 R t) ∈ Icc 0 1) :
    Integrable (fun t ↦ w (x + circleMap 0 R t)) angleMeasure := by
  apply Integrable.of_bound (hm.comp (measurable_const.add (continuous_circleMap 0 R).measurable)).aestronglyMeasurable 1
  filter_upwards [hb] with t ht
  change ‖w (x + circleMap 0 R t)‖ ≤ 1
  simpa only [Real.norm_of_nonneg ht.1] using ht.2

/-- Almost every angular displacement excludes positive weights at both endpoints,
for almost every center. This is stronger than checking one chosen ray. -/
lemma ae_exclusion_of_zero_defect {w : Plane → ℝ} (hm : Measurable w)
    (hb : ∀ᵐ x ∂volume, w x ∈ Icc 0 1) (hz : ∀ᵐ x ∂volume, w x * circ w 1 x = 0) :
    ∀ᵐ t ∂angleMeasure, ∀ᵐ x ∂volume, ¬ (0 < w x ∧ 0 < w (x + circleMap 0 1 t)) := by
  apply (Measure.ae_ae_comm ?_).mp
  · filter_upwards [hz, ae_angle_bounds hm hb 1] with x hx hbx
    by_cases hp : 0 < w x
    · have he := (mul_eq_zero.mp hx).resolve_left hp.ne'
      rw [circ_eq_angle] at he
      have ha := (integral_eq_zero_iff_of_nonneg_ae (hbx.mono fun _ h ↦ h.1)
        (integrable_angular_of_bounds hm 1 x hbx)).mp he
      filter_upwards [ha] with t ht h
      exact h.2.ne' ht
    · exact .of_forall fun t h ↦ hp h.1
  · exact ((measurableSet_lt measurable_const (hm.comp measurable_fst)).inter
      (measurableSet_lt measurable_const (hm.comp (measurable_fst.add
        ((continuous_circleMap 0 1).measurable.comp measurable_snd))))).compl

/-- Disk version of unit independence for the unrounded positive support. -/
theorem mass_add_le_one_of_zero_defect {w : Plane → ℝ} (hm : Measurable w)
    (hb : ∀ᵐ x ∂volume, w x ∈ Icc 0 1) (hz : ∀ᵐ x ∂volume, w x * circ w 1 x = 0)
    (x y : Plane) (hxy : dist x y = 1) (r : ℝ) :
    mass {p | 0 < w p} x r + mass {p | 0 < w p} y r ≤ 1 := by
  let A := {p | 0 < w p}
  let z := circleMap 0 1
  let g (t : ℝ) := mass A x r + mass A (x + z t) r
  have hmA : MeasurableSet A := measurableSet_lt measurable_const hm
  have hg : Continuous g := continuous_const.add ((continuous_mass A r).comp
    (continuous_const.add (continuous_circleMap 0 1)))
  have hle : ∀ᵐ t ∂angleMeasure, g t ≤ 1 := by
    filter_upwards [ae_exclusion_of_zero_defect hm hb hz] with t ht
    apply mass_add_le_one_of_offsets hmA.nullMeasurableSet
    filter_upwards [(measurePreserving_add_left volume x).quasiMeasurePreserving.ae ht] with u hu
    change ¬ (0 < w (x + u) ∧ 0 < w (x + z t + u))
    rwa [add_right_comm x (z t) u]
  have hc : ENNReal.ofReal ((2 * π)⁻¹) ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr (inv_pos.mpr two_pi_pos)
  have hI : ∀ᵐ t ∂volume.restrict (Ioc 0 (2 * π)), g t ≤ 1 := by
    simpa only [ae_iff, angleMeasure, Measure.smul_apply, smul_eq_mul, mul_eq_zero, hc,
      false_or] using hle
  have heq : (fun t ↦ min (g t) 1) =ᵐ[volume.restrict (Ioc 0 (2 * π))] g :=
    hI.mono fun _ h ↦ min_eq_left h
  have hall := Measure.eqOn_Ioc_of_ae_eq volume heq (hg.min continuous_const).continuousOn hg.continuousOn
  have hy : y ∈ circleMap x 1 '' Ioc 0 (2 * π) := by
    rw [image_circleMap_Ioc, abs_one, mem_sphere, dist_comm]; exact hxy
  obtain ⟨t, ht, he⟩ := hy
  have hz' : x + z t = y := by simpa [z, circleMap] using he
  simpa only [g, hz', A] using (min_eq_left_iff.mp (hall ht))

/-- Full (not a.e.) exclusion of unit chords in the canonical density-one representative. -/
theorem independent_positive_densityOne {w : Plane → ℝ} (hm : Measurable w)
    (hb : ∀ᵐ x ∂volume, w x ∈ Icc 0 1) (hz : ∀ᵐ x ∂volume, w x * circ w 1 x = 0) :
    Independent (densityOne {p | 0 < w p}) :=
  independent_densityOne (mass_add_le_one_of_zero_defect hm hb hz)

end HN.Repair
