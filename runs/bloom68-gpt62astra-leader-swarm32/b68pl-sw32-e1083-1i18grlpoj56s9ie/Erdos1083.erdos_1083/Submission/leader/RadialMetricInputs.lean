import Submission.MetricCurveMass
import Submission.RadialIdeals
import Submission.CommonDegree

/-! # Physical curve mass for the finite radial estimate

Count distinct sites in the image of a Euclidean cloud or a gnomonic chart, using the
number of distances in the original physical cloud. In particular, antipodes need not
be removed before taking the gnomonic image. The only further geometric input to the
`curveData` constructors is the stationary bound for the same constant `C`.
-/

namespace Erdos1083.RadialMetricInputs

open Finset MetricCurveMass RadialIdeals

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

variable {K : Type*} [Field K]

/-- A finite projection computes the same degree used by the radial theorem. Its
field degree is positive and its Hilbert upper bound is linear in dimension one. -/
private theorem degree_inputs [Infinite K] (i : Curve K) :
    HilbBound (Ideal.Quotient.mkₐ K i.val) (curveDegree i) ∧ 1 ≤ curveDegree i := by
  have : i.val.IsPrime := i.property.1
  obtain ⟨_, _, _, h⟩ := NormField.exists_projection i.val
  have := h.finite
  rw [curveDegree, h.degree_eq i.val]
  refine ⟨fun n => ?_, Module.finrank_pos⟩
  change BezoutCut.hilb i.val n ≤ _
  simpa only [i.property.2, Nat.choose_one_right] using (h.hasDegree i.val).upper n

private theorem on_quotient (i : Curve K) {w : Fin 3 → K} (hw : onCurve i w) :
    On (Ideal.Quotient.mkₐ K i.val) w := by
  have hker : RingHom.ker (Ideal.Quotient.mkₐ K i.val) = i.val := Ideal.mk_ker
  exact hker.le.trans hw

/-- Absorb the one exceptional anchor, even if the palette is empty. -/
private theorem scale_mass {s r C e : ℕ} (hr : 1 ≤ r) (hC : 3 ≤ C) (hs : s ≤ r^2)
    (he : 1 ≤ e) : 2*s*e + 1 ≤ C*r^2*e := by
  calc
    2*s*e + 1 ≤ 2*r^2*e + r^2*e :=
      Nat.add_le_add (Nat.mul_le_mul_right e (Nat.mul_le_mul_left 2 hs))
        (Nat.mul_pos (pow_pos hr 2) he)
    _ = 3*r^2*e := by ring
    _ ≤ C*r^2*e := Nat.mul_le_mul_right e (Nat.mul_le_mul_right _ hC)

local instance [Algebra ℝ K] : Infinite K :=
  Infinite.of_injective (algebraMap ℝ K) (algebraMap ℝ K).injective

variable [Algebra ℝ K] [DecidableEq K]

open Classical in
/-- Weak physical mass of an affine prime curve in an ordinary Euclidean cloud. -/
theorem hmass_euclidean (Q : Finset (E 3)) {r C : ℕ} (hr : 1 ≤ r) (hC : 3 ≤ C)
    (hs : distinctDistances Q ≤ r^2) :
    ∀ i : Curve K, ((Q.image (coordK K)).filter (onCurve i)).card ≤ C*r^2*curveDegree i := by
  classical
  intro i
  have : i.val.IsPrime := i.property.1
  obtain ⟨hil, he⟩ := degree_inputs i
  refine (euclidean_mass (Ideal.Quotient.mkₐ K i.val) hil Q _ ?_ ?_).trans (scale_mass hr hC hs he)
  · intro w hw
    obtain ⟨p, hp, rfl⟩ := mem_image.mp (mem_filter.mp hw).1
    exact ⟨p, hp, rfl⟩
  · exact fun _ hw => on_quotient i (mem_filter.mp hw).2

open Classical in
/-- Weak mass of a curve in the gnomonic image of unit sites. The frame is an actual
linear isometry, and the palette is measured on `Q`, not on its gnomonic image. -/
theorem hmass_gnomonic (Q : Finset (E 4)) (R : E 4 ≃ₗᵢ[ℝ] E 4)
    (hunit : ∀ p ∈ Q, ‖p‖ = 1) (hchart : ∀ p ∈ Q, (R p) 0 ≠ 0)
    {r C : ℕ} (hr : 1 ≤ r) (hC : 3 ≤ C) (hs : distinctDistances Q ≤ r^2) :
    ∀ i : Curve K, ((Q.image (fun p => siteK K (R p))).filter (onCurve i)).card ≤
      C*r^2*curveDegree i := by
  classical
  intro i
  have : i.val.IsPrime := i.property.1
  obtain ⟨hil, he⟩ := degree_inputs i
  refine (gnomonic_mass (d := 3) R R.isometry (Ideal.Quotient.mkₐ K i.val) hil Q
    (fun p hp => (R.norm_map p).trans (hunit p hp)) _ ?_ ?_).trans (scale_mass hr hC hs he)
  · intro w hw
    obtain ⟨p, hp, rfl⟩ := mem_image.mp (mem_filter.mp hw).1
    exact ⟨p, hp, hchart p hp, rfl⟩
  · exact fun _ hw => on_quotient i (mem_filter.mp hw).2

/-- Radial curve data on the complexified (or extension-field) Euclidean coordinates. -/
theorem curveData_euclidean [IsAlgClosed K] (Q : Finset (E 3)) {r C : ℕ}
    (hr : 1 ≤ r) (hC : 3 ≤ C) (hs : distinctDistances Q ≤ r^2)
    (hStationary : StationaryBound K C) :
    RadialLine.CurveData (Q.image (coordK K)) r C curveDegree onCurve onCone
      (fun i => curveDegree i ≤ 1) :=
  RadialIdeals.curveData _ r C (fun I hI => have := hI; Affine.exists_hasDegree_of_prime I)
    (hmass_euclidean Q hr hC hs) hStationary

/-- Radial curve data on distinct gnomonic sites in a fixed nonvanishing chart. -/
theorem curveData_gnomonic [IsAlgClosed K] (Q : Finset (E 4)) (R : E 4 ≃ₗᵢ[ℝ] E 4)
    (hunit : ∀ p ∈ Q, ‖p‖ = 1) (hchart : ∀ p ∈ Q, (R p) 0 ≠ 0)
    {r C : ℕ} (hr : 1 ≤ r) (hC : 3 ≤ C) (hs : distinctDistances Q ≤ r^2)
    (hStationary : StationaryBound K C) :
    RadialLine.CurveData (Q.image (fun p => siteK K (R p))) r C curveDegree onCurve onCone
      (fun i => curveDegree i ≤ 1) :=
  RadialIdeals.curveData _ r C (fun I hI => have := hI; Affine.exists_hasDegree_of_prime I)
    (hmass_gnomonic Q R hunit hchart hr hC hs) hStationary

end Erdos1083.RadialMetricInputs
