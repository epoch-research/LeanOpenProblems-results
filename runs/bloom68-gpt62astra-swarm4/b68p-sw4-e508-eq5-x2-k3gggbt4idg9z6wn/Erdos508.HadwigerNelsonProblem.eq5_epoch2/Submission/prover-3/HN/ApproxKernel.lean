import Submission.HN.ApproxWeak
import Submission.HN.SmoothingCircle

/-! # The real circular averaging kernel on bounded Borel data

In `circ_self_adjoint` only the test is required to be integrable on the plane;
the other factor may, for example, be a color indicator on the whole plane.
-/
namespace HN.Approx
open MeasureTheory Metric Filter Set Real Smoothing
open scoped ENNReal Topology

lemma norm_le_one_of_unit {a : ℝ} (h : a ∈ Icc 0 1) : ‖a‖ ≤ 1 := by
  simpa only [Real.norm_of_nonneg h.1] using h.2

lemma disk_L2_of_bound {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {v : Plane → E} (hv : Measurable v) {B : ℝ} (hb : ∀ x, ‖v x‖ ≤ B)
    (R : ℝ) : MemLp v 2 (volume.restrict (disk R)) := by
  let : IsFiniteMeasure (volume.restrict (disk R)) := isFiniteMeasure_restrict.mpr measure_closedBall_lt_top.ne
  exact MemLp.of_bound hv.aestronglyMeasurable B (.of_forall hb)

lemma integrable_on_angle {f : Plane → ℝ} (hm : Measurable f) {B : ℝ} (hb : ∀ x, ‖f x‖ ≤ B)
    (x : Plane) (R : ℝ) : Integrable (fun θ ↦ f (x + circleMap 0 R θ)) angleMeasure := by
  have h : Measurable (fun θ ↦ f (x + circleMap 0 R θ)) := hm.comp
    (measurable_const.add (continuous_circleMap 0 R).measurable)
  exact Integrable.of_bound h.aestronglyMeasurable B (.of_forall fun _ ↦ hb _)

/-- Bounds for the actual representative at every center. -/
lemma circ_unit_interval {f : Plane → ℝ} (hb : ∀ x, f x ∈ Icc 0 1) (R : ℝ) (x : Plane) :
    circ f R x ∈ Icc 0 1 := by
  rw [circ_eq_angle]
  constructor
  · exact integral_nonneg fun _ ↦ (hb _).1
  · apply (le_abs_self _).trans
    simpa using norm_integral_le_of_norm_le_const (μ := angleMeasure)
      (f := fun θ ↦ f (x + circleMap 0 R θ)) (.of_forall fun _ ↦ norm_le_one_of_unit (hb _))

/-- Translation Fubini and invariance under the half turn, with no plane-integrability
assumption on the bounded function. In particular this identifies the adjoint kernel on
all bounded measurable tests of bounded support. -/
theorem circ_self_adjoint {f g : Plane → ℝ} (hf : Measurable f) (hg : Measurable g)
    {B : ℝ} (hb : ∀ x, ‖f x‖ ≤ B) (hi : Integrable g) (R : ℝ) :
    (∫ x, g x * circ f R x) = ∫ y, f y * circ g R y := by
  let z := circleMap 0 R
  let F (x : Plane) (t : ℝ) := g x * f (x + z t)
  let G (x : Plane) (t : ℝ) := f x * g (x - z t)
  have hz : Measurable z := (continuous_circleMap 0 R).measurable
  have hf' : Measurable (fun p : Plane × ℝ ↦ f (p.1 + z p.2)) := by fun_prop
  have hg' : Measurable (fun p : Plane × ℝ ↦ g (p.1 - z p.2)) := by fun_prop
  have hF : Integrable (Function.uncurry F) (volume.prod angleMeasure) :=
    (hi.comp_fst angleMeasure).mul_bdd hf'.aestronglyMeasurable (.of_forall fun p ↦ hb _)
  have hgs : Integrable (fun p : Plane × ℝ ↦ g (p.1 - z p.2)) (volume.prod angleMeasure) := by
    apply (integrable_prod_iff' hg'.aestronglyMeasurable).mpr
    constructor
    · exact .of_forall fun t ↦ (measurePreserving_sub_right volume (z t)).integrable_comp_of_integrable hi
    · simpa only [integral_sub_right_eq_self (fun x ↦ ‖g x‖)] using
        (integrable_const (μ := angleMeasure) (∫ x, ‖g x‖))
  have hG : Integrable (Function.uncurry G) (volume.prod angleMeasure) :=
    hgs.bdd_mul (hf.comp measurable_fst).aestronglyMeasurable (.of_forall fun p ↦ hb _)
  have hθ (t : ℝ) : (∫ x, F x t) = ∫ y, G y t := by
    simpa [F, G, mul_comm] using integral_add_right_eq_self (μ := volume) (fun y ↦ f y * g (y - z t)) (z t)
  have he (y : Plane) : (∫ t, g (y - z t) ∂angleMeasure) = circ g R y := by
    calc
      _ = circ g (-R) y := by rw [circ_eq_angle]; simp [z, circleMap_zero, sub_eq_add_neg]
      _ = _ := circleAverage_neg_radius
  calc
    _ = ∫ x, ∫ t, F x t ∂angleMeasure := by simp [F, z, circ_eq_angle, integral_const_mul]
    _ = ∫ t, ∫ x, F x t ∂volume ∂angleMeasure := integral_integral_swap hF
    _ = ∫ t, ∫ y, G y t ∂volume ∂angleMeasure := by simp only [hθ]
    _ = ∫ y, ∫ t, G y t ∂angleMeasure := (integral_integral_swap hG).symm
    _ = _ := by simp only [G, integral_const_mul, he]

end HN.Approx
