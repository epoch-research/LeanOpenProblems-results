import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Probability.ConditionalProbability
import Submission.HNTemp.LocalHue15

/-!
# Absolute continuity of a sum of two rotating vectors

In real coordinates the Jacobian determinant is the product of the radii times the
sine of the difference of the two shifted angles. Its zero set has countable vertical
sections. At a regular point the strict derivative gives a local lower bound on image
volume; hence preimages of null sets are locally null off the critical set.
-/

noncomputable section
namespace HNArcSumAC

open MeasureTheory Set Filter
open scoped Topology ENNReal NNReal

/-- The unit vector of angle `t`, using the complex exponential. -/
def ang (t : ℝ) : ℂ := Complex.exp ((t : ℂ) * Complex.I)

/-- Independently rotate `u` and `v` by the two input angles, then add. -/
def ans (u v : ℂ) (p : ℝ × ℝ) : ℂ := ang p.1 * u + ang p.2 * v

private lemma ang_mul_polar (s : ℝ) (u : ℂ) :
    ang s * u = (‖u‖ : ℂ) * ang (s + u.arg) := by
  rw [ang, ang, Complex.ofReal_add, add_mul, Complex.exp_add, mul_left_comm (‖u‖ : ℂ),
    Complex.norm_mul_exp_arg_mul_I]

private def coords (u v : ℂ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (‖u‖ * Real.cos (p.1 + u.arg) + ‖v‖ * Real.cos (p.2 + v.arg),
   ‖u‖ * Real.sin (p.1 + u.arg) + ‖v‖ * Real.sin (p.2 + v.arg))

private lemma coords_ans (u v : ℂ) (p : ℝ × ℝ) :
    Complex.measurableEquivRealProd (ans u v p) = coords u v p := by
  rw [ans, ang_mul_polar, ang_mul_polar p.2]
  simp only [Complex.measurableEquivRealProd_apply, Complex.add_re,
    Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, add_zero, ang, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, coords]

private def jac (u v : ℂ) (p : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (Matrix.toLin (.finTwoProd ℝ) (.finTwoProd ℝ)
    !![‖u‖ * -Real.sin (p.1 + u.arg), ‖v‖ * -Real.sin (p.2 + v.arg);
       ‖u‖ * Real.cos (p.1 + u.arg), ‖v‖ * Real.cos (p.2 + v.arg)]).toContinuousLinearMap

private lemma deriv_coords (u v : ℂ) (p : ℝ × ℝ) :
    HasStrictFDerivAt (coords u v) (jac u v p) p := by
  have hs := (hasStrictFDerivAt_fst (𝕜 := ℝ) (p := p)).add_const u.arg
  have ht := (hasStrictFDerivAt_snd (𝕜 := ℝ) (p := p)).add_const v.arg
  unfold coords jac
  rw [Matrix.toLin_finTwoProd_toContinuousLinearMap]
  simpa only [smul_smul, Pi.add_apply] using!
    ((hs.cos.const_mul ‖u‖).add (ht.cos.const_mul ‖v‖)).prodMk
      ((hs.sin.const_mul ‖u‖).add (ht.sin.const_mul ‖v‖))

private lemma det_jac (u v : ℂ) (p : ℝ × ℝ) :
    (jac u v p).det = ‖u‖ * ‖v‖ * Real.sin ((p.2 + v.arg) - (p.1 + u.arg)) := by
  simp only [jac, LinearMap.det_toContinuousLinearMap, LinearMap.det_toLin, Matrix.det_fin_two_of,
    Real.sin_sub]
  ring

private lemma ae_regular {u v : ℂ} (hu : u ≠ 0) (hv : v ≠ 0) :
    ∀ᵐ p : ℝ × ℝ, (jac u v p).det ≠ 0 := by
  have hsin : ∀ᵐ p : ℝ × ℝ, Real.sin ((p.2 + v.arg) - (p.1 + u.arg)) ≠ 0 := by
    rw [Measure.volume_eq_prod]
    apply (Measure.ae_prod_iff_ae_ae ?_).2
    · refine ae_of_all _ fun s ↦ ?_
      let g : ℤ → ℝ := fun n ↦ n * Real.pi + (s + u.arg) - v.arg
      filter_upwards [(countable_range g).ae_notMem volume] with t ht
      intro heq
      obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 heq
      exact ht ⟨n, by dsimp [g] at *; linarith⟩
    · exact (isOpen_ne_fun (by fun_prop) continuous_const).measurableSet
  filter_upwards [hsin] with p hp
  rw [det_jac]
  exact mul_ne_zero (mul_ne_zero (norm_ne_zero_iff.mpr hu) (norm_ne_zero_iff.mpr hv)) hp

/-- A measurable self-map of a finite dimensional real space is nonsingular for Haar
measure if it has a strict derivative of nonzero determinant almost everywhere. No
global injectivity or bound on the multiplicity of the map is needed. -/
theorem quasiMeasurePreserving_of_ae_hasStrictFDerivAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    {f : E → E} (hf : Measurable f)
    (hreg : ∀ᵐ x ∂μ, ∃ A : E →L[ℝ] E, HasStrictFDerivAt f A x ∧ A.det ≠ 0) :
    Measure.QuasiMeasurePreserving f μ μ := by
  refine ⟨hf, Measure.AbsolutelyContinuous.mk fun t htm ht ↦ ?_⟩
  rw [Measure.map_apply hf htm]
  let s : Set E := (f ⁻¹' t) ∩ {x | ∃ A : E →L[ℝ] E, HasStrictFDerivAt f A x ∧ A.det ≠ 0}
  apply measure_mono_null_ae (t := s)
  · filter_upwards [hreg] with x hx using fun hxt ↦ ⟨hxt, hx⟩
  refine measure_null_of_locally_null s fun x hx ↦ ?_
  obtain ⟨A, hD, hA⟩ := hx.2
  obtain ⟨m, hmpos, hmlt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp
    (ENNReal.ofReal_pos.mpr (abs_pos.mpr hA))
  obtain ⟨δ, hδ, hδpos⟩ :=
    ((mul_le_addHaar_image_of_lt_det μ A hmlt).and self_mem_nhdsWithin).exists
  obtain ⟨U, hU, hApprox⟩ := hD.approximates_deriv_on_nhds (Or.inr hδpos)
  refine ⟨U ∩ s, inter_mem (mem_nhdsWithin_of_mem_nhds hU) self_mem_nhdsWithin, ?_⟩
  have hnull : μ (f '' (U ∩ s)) = 0 :=
    measure_mono_null (image_subset_iff.mpr fun y hy ↦ hy.2.1) ht
  have hle := hδ (U ∩ s) f (hApprox.mono_set inter_subset_left)
  rw [hnull, nonpos_iff_eq_zero, mul_eq_zero] at hle
  exact hle.resolve_left hmpos.ne'

/-- The angle sum has absolutely continuous pushforward even for unrestricted volume. -/
theorem quasiMeasurePreserving_ans {u v : ℂ} (hu : u ≠ 0) (hv : v ≠ 0) :
    Measure.QuasiMeasurePreserving (ans u v) volume volume := by
  have hcoords : Measure.QuasiMeasurePreserving (coords u v) volume volume := by
    refine quasiMeasurePreserving_of_ae_hasStrictFDerivAt volume ?_ ?_
    · exact (continuous_iff_continuousAt.mpr fun p ↦ (deriv_coords u v p).continuousAt).measurable
    · filter_upwards [ae_regular hu hv] with p hp using ⟨jac u v p, deriv_coords u v p, hp⟩
  have heq : ans u v = Complex.measurableEquivRealProd.symm ∘ coords u v := by
    funext p
    rw [Function.comp_apply, ← coords_ans, MeasurableEquiv.symm_apply_apply]
  rw [heq]
  exact Complex.volume_preserving_equiv_real_prod.symm.quasiMeasurePreserving.comp hcoords

/-- For any absolutely continuous law on angles (probability or not), the sum of the
rotated nonzero vectors has an absolutely continuous law on `ℂ`. -/
theorem map_ans_absolutelyContinuous {u v : ℂ} (hu : u ≠ 0) (hv : v ≠ 0)
    {μ : Measure (ℝ × ℝ)} (hμ : μ ≪ volume) :
    μ.map (ans u v) ≪ volume :=
  ((quasiMeasurePreserving_ans hu hv).mono_left hμ).absolutelyContinuous

/-- In particular, the parameter restriction can be *any* set, not just a regular disk. -/
theorem map_ans_restrict_absolutelyContinuous {u v : ℂ} (hu : u ≠ 0) (hv : v ≠ 0)
    (P : Set (ℝ × ℝ)) : (volume.restrict P).map (ans u v) ≪ volume :=
  map_ans_absolutelyContinuous hu hv Measure.absolutelyContinuous_restrict

/-- Normalized restriction of angle volume to the open parameter ball of radius `r`
about `(0,0)` (the usual product metric on `ℝ × ℝ`). -/
def angleLaw (r : ℝ) : Measure (ℝ × ℝ) :=
  ProbabilityTheory.cond volume (Metric.ball 0 r)

theorem angleLaw_isProbabilityMeasure {r : ℝ} (hr : 0 < r) : IsProbabilityMeasure (angleLaw r) :=
  ProbabilityTheory.cond_isProbabilityMeasure_of_finite
    (Metric.measure_ball_pos volume 0 hr).ne' measure_ball_ne_top

theorem angleLaw_absolutelyContinuous (r : ℝ) : angleLaw r ≪ volume :=
  ProbabilityTheory.cond_absolutelyContinuous

theorem angleLaw_ae_mem_ball (r : ℝ) : ∀ᵐ p ∂angleLaw r, p ∈ Metric.ball 0 r :=
  ProbabilityTheory.ae_cond_mem Metric.isOpen_ball.measurableSet

/-- Every neighborhood of `(0,0)` contains the closure of a parameter ball whose
normalized volume is one common probability law for the four indicated angle sums. -/
theorem exists_common_probability {a b : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hab : ‖a - b‖ = 1) {U : Set (ℝ × ℝ)} (hU : U ∈ 𝓝 0) :
    ∃ r : ℝ, 0 < r ∧ Metric.closedBall (0 : ℝ × ℝ) r ⊆ U ∧
      IsProbabilityMeasure (angleLaw r) ∧ angleLaw r ≪ volume ∧
      (∀ᵐ p ∂angleLaw r, p ∈ U) ∧
      (angleLaw r).map (ans a (-a)) ≪ volume ∧
      (angleLaw r).map (ans b (-b)) ≪ volume ∧
      (angleLaw r).map (ans a (b - a)) ≪ volume ∧
      (angleLaw r).map (ans b (a - b)) ≪ volume := by
  obtain ⟨r, hr, hrU⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hU
  have ha' : a ≠ 0 := norm_ne_zero_iff.mp (ha ▸ one_ne_zero)
  have hb' : b ≠ 0 := norm_ne_zero_iff.mp (hb ▸ one_ne_zero)
  have hab' : a - b ≠ 0 := norm_ne_zero_iff.mp (hab ▸ one_ne_zero)
  have hba' : b - a ≠ 0 := sub_ne_zero.mpr (sub_ne_zero.mp hab').symm
  have hμ := angleLaw_absolutelyContinuous r
  exact ⟨r, hr, hrU, angleLaw_isProbabilityMeasure hr, hμ,
    (angleLaw_ae_mem_ball r).mono fun _ hp ↦ hrU (Metric.ball_subset_closedBall hp),
    map_ans_absolutelyContinuous ha' (neg_ne_zero.mpr ha') hμ,
    map_ans_absolutelyContinuous hb' (neg_ne_zero.mpr hb') hμ,
    map_ans_absolutelyContinuous ha' hba' hμ,
    map_ans_absolutelyContinuous hb' hab' hμ⟩

end HNArcSumAC
