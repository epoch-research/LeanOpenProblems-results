import Submission.HN.HNMask9Geometry
import Submission.HN.HNArcSumAC

/-! # Absolute continuity of rotated, translated vertex positions

For every nonzero velocity the Jacobian in angle/time coordinates only vanishes at
the time of closest approach to zero. In particular the conclusion holds for *all*
nine vertices simultaneously, including the center. -/

noncomputable section
namespace HNMask9Geometry

open MeasureTheory Filter Set
open scoped Topology

/-- A rotating straight-line track with arbitrary intercept and velocity. -/
def track (a w : ℂ) (q : ℝ × ℝ) : ℂ := ang q.1 * (a + (q.2:ℂ)*w)

private def coords (a w : ℂ) (q : ℝ × ℝ) : ℝ × ℝ :=
  (Real.cos q.1 * (a.re+q.2*w.re) - Real.sin q.1 * (a.im+q.2*w.im),
   Real.sin q.1 * (a.re+q.2*w.re) + Real.cos q.1 * (a.im+q.2*w.im))

private theorem track_coords (a w : ℂ) (q : ℝ × ℝ) :
    Complex.measurableEquivRealProd (track a w q) = coords a w q := by
  simp only [track, ang, Complex.measurableEquivRealProd_apply, coords, Complex.mul_re, Complex.mul_im,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
  congr 1; ring

private def jac (a w : ℂ) (q : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (Matrix.toLin (.finTwoProd ℝ) (.finTwoProd ℝ)
    !![-Real.sin q.1 * (a.re+q.2*w.re) - Real.cos q.1 * (a.im+q.2*w.im),
       Real.cos q.1 * w.re - Real.sin q.1 * w.im;
       Real.cos q.1 * (a.re+q.2*w.re) - Real.sin q.1 * (a.im+q.2*w.im),
       Real.sin q.1 * w.re + Real.cos q.1 * w.im]).toContinuousLinearMap

private theorem hasD (a w : ℂ) (q : ℝ × ℝ) : HasStrictFDerivAt (coords a w) (jac a w q) q := by
  have hs := hasStrictFDerivAt_fst (𝕜 := ℝ) (p := q)
  have ht := hasStrictFDerivAt_snd (𝕜 := ℝ) (p := q)
  have hx := (ht.mul_const w.re).const_add a.re
  have hy := (ht.mul_const w.im).const_add a.im
  have hh := ((hs.cos.mul hx).sub (hs.sin.mul hy)).prodMk ((hs.sin.mul hx).add (hs.cos.mul hy))
  convert! hh using 1
  unfold jac
  rw [Matrix.toLin_finTwoProd_toContinuousLinearMap]
  ext <;> simp [smul_eq_mul] <;> ring

private theorem det_jac (a w : ℂ) (q : ℝ × ℝ) :
    (jac a w q).det = -(a.re*w.re + a.im*w.im + q.2 * Complex.normSq w) := by
  simp only [jac, LinearMap.det_toContinuousLinearMap, LinearMap.det_toLin, Matrix.det_fin_two_of,
    Complex.normSq_apply]
  linear_combination -(a.re*w.re + a.im*w.im + q.2*(w.re*w.re+w.im*w.im)) *
    (Real.sin_sq_add_cos_sq q.1)

private theorem regular_ae (a : ℂ) {w : ℂ} (hw : w ≠ 0) : ∀ᵐ q : ℝ × ℝ, (jac a w q).det ≠ 0 := by
  let t₀ := -(a.re*w.re + a.im*w.im)/Complex.normSq w
  have hne : ∀ᵐ t : ℝ, t ≠ t₀ := (countable_singleton t₀).ae_notMem volume
  rw [Measure.volume_eq_prod]
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae hne] with q hq
  rw [det_jac]
  intro hz
  apply hq
  apply (eq_div_iff (Complex.normSq_pos.mpr hw).ne').mpr
  linarith

/-- Nonsingularity for unrestricted two-dimensional volume, with no injectivity
assumption and no exceptional set of intercepts. -/
theorem quasiMeasurePreserving_track (a : ℂ) {w : ℂ} (hw : w ≠ 0) :
    Measure.QuasiMeasurePreserving (track a w) volume volume := by
  have hcoords : Measure.QuasiMeasurePreserving (coords a w) volume volume := by
    refine HNArcSumAC.quasiMeasurePreserving_of_ae_hasStrictFDerivAt volume ?_ ?_
    · exact (continuous_iff_continuousAt.mpr fun q ↦ (hasD a w q).continuousAt).measurable
    · filter_upwards [regular_ae a hw] with q hq using ⟨jac a w q, hasD a w q, hq⟩
  have heq : track a w = Complex.measurableEquivRealProd.symm ∘ coords a w := by
    funext q; rw [Function.comp_apply, ← track_coords, MeasurableEquiv.symm_apply_apply]
  rw [heq]
  exact Complex.volume_preserving_equiv_real_prod.symm.quasiMeasurePreserving.comp hcoords

theorem quasiMeasurePreserving_pose (j : Fin 9) : Measure.QuasiMeasurePreserving (pose j) volume volume :=
  quasiMeasurePreserving_track _ (show v ≠ 0 by intro h; have := congrArg Complex.re h; norm_num [v] at this)

theorem map_pose_absolutelyContinuous (j : Fin 9) {μ : Measure (ℝ × ℝ)} (hμ : μ ≪ volume) :
    μ.map (pose j) ≪ volume := ((quasiMeasurePreserving_pose j).mono_left hμ).absolutelyContinuous

/-- One pose avoids all nine (possibly different) planar null exceptional sets, for
a.e. parameter pair under any absolutely continuous parameter law. -/
theorem ae_all_pose {P : Fin 9 → ℂ → Prop} (hP : ∀ j, ∀ᵐ z : ℂ, P j z)
    {μ : Measure (ℝ × ℝ)} (hμ : μ ≪ volume) : ∀ᵐ q ∂μ, ∀ j, P j (pose j q) :=
  eventually_all.mpr fun j ↦ ((quasiMeasurePreserving_pose j).mono_left hμ).ae (hP j)

end HNMask9Geometry
