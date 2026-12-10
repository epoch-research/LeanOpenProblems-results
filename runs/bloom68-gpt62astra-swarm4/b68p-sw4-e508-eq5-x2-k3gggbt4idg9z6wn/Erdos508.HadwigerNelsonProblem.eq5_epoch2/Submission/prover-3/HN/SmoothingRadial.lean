import Submission.HN.Circle

/-! # The homogeneous half-derivative increment multiplier on the plane

The angular character increment is bounded by both `2π |t| |ξ|` and `2`.
In polar coordinates we split the radial integral at `1 / |ξ|`.
-/

namespace HN.Smoothing
open MeasureTheory Real Set
open scoped FourierTransform ENNReal RealInnerProductSpace

noncomputable def radialConstant : ℝ := ((2 * π) ^ 2 + 4) * (2 * π)

lemma radialConstant_pos : 0 < radialConstant := by unfold radialConstant; positivity

noncomputable def phaseKernel (t ξ : Plane) : ℝ≥0∞ :=
  ENNReal.ofReal (‖(𝐞 (inner ℝ t ξ) : ℂ) - 1‖ ^ 2 / ‖t‖ ^ 3)

lemma measurable_phaseKernel : Measurable (fun p : Plane × Plane ↦ phaseKernel p.1 p.2) := by
  fun_prop [phaseKernel, fourierChar_apply]

private lemma increment_linear (t ξ : Plane) :
    ‖(𝐞 (inner ℝ t ξ) : ℂ) - 1‖ ≤ (2 * π * ‖ξ‖) * ‖t‖ := by
  rw [fourierChar_apply, mul_comm _ Complex.I]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos two_pi_pos]
  exact (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm t ξ) two_pi_pos.le).trans_eq (by ring)

private lemma increment_two (t ξ : Plane) : ‖(𝐞 (inner ℝ t ξ) : ℂ) - 1‖ ≤ 2 := by
  simpa only [Circle.norm_coe, norm_one, one_add_one_eq_two] using
    norm_sub_le (𝐞 (inner ℝ t ξ) : ℂ) (1 : ℂ)

private noncomputable def profile (a r : ℝ) : ℝ≥0∞ :=
  if r ≤ a⁻¹ then ENNReal.ofReal ((2 * π * a)^2) else ENNReal.ofReal (4 * r^(-2 : ℝ))

private lemma polar_bound (ξ : Plane) (p : ℝ × ℝ) (hr : 0 < p.1) :
    ENNReal.ofReal p.1 * phaseKernel (Complex.polarCoord.symm p) ξ ≤ profile ‖ξ‖ p.1 := by
  let t := Complex.polarCoord.symm p
  have hn : ‖t‖ = p.1 := (Complex.norm_polarCoord_symm p).trans (abs_of_pos hr)
  change ENNReal.ofReal p.1 * ENNReal.ofReal (‖(𝐞 (inner ℝ t ξ) : ℂ) - 1‖ ^ 2 / ‖t‖^3) ≤ _
  rw [← ENNReal.ofReal_mul hr.le, hn]
  have he : ∀ b : ℝ, p.1 * (b^2 / p.1^3) = b^2 / p.1^2 := by intro b; field_simp
  rw [he, profile]
  split_ifs
  · apply ENNReal.ofReal_le_ofReal
    apply (div_le_iff₀ (sq_pos_of_pos hr)).mpr
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) ((increment_linear t ξ).trans_eq (by rw [hn])) 2
  · apply ENNReal.ofReal_le_ofReal
    rw [Real.rpow_neg hr.le, Real.rpow_two, ← div_eq_mul_inv]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    simpa only [show (2:ℝ)^2 = 4 by norm_num] using
      pow_le_pow_left₀ (norm_nonneg _) (increment_two t ξ) 2

private lemma integral_profile {a : ℝ} (ha : 0 < a) :
    (∫⁻ r in Ioi 0, profile a r) = ENNReal.ofReal (((2 * π)^2 + 4) * a) := by
  have hi : 0 < a⁻¹ := inv_pos.mpr ha
  rw [← Ioc_union_Ioi_eq_Ioi hi.le, lintegral_union measurableSet_Ioi Ioc_disjoint_Ioi_same]
  have lo : (∫⁻ r in Ioc 0 a⁻¹, profile a r) = ENNReal.ofReal ((2 * π * a)^2 * a⁻¹) := by
    rw [setLIntegral_congr_fun (f := profile a) measurableSet_Ioc (g := fun _ ↦ ENNReal.ofReal ((2 * π * a)^2))
      (fun x hx ↦ if_pos hx.2), setLIntegral_const, volume_Ioc, sub_zero,
      ENNReal.ofReal_mul (sq_nonneg _)]
  have hi' : (∫⁻ r in Ioi a⁻¹, profile a r) = ENNReal.ofReal (4 * a) := by
    have hI := integrableOn_Ioi_rpow_of_lt (a := (-2:ℝ)) (by norm_num) hi
    rw [setLIntegral_congr_fun (f := profile a) measurableSet_Ioi (g := fun r ↦ ENNReal.ofReal (4 * r ^ (-2:ℝ)))
      (fun x hx ↦ if_neg (not_le.mpr hx)), ← ofReal_integral_eq_lintegral_ofReal
        (hI.const_mul 4) (by filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with r hr
                             exact mul_nonneg (by norm_num) (Real.rpow_nonneg (hi.trans hr).le _)),
        integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1) hi]
    norm_num [Real.rpow_neg_one]
  rw [lo, hi', ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  field_simp

/-- Fourier-side kernel bound uniform in frequency, including the zero frequency. -/
theorem phaseKernel_bound (ξ : Plane) :
    (∫⁻ t : Plane, phaseKernel t ξ) ≤ ENNReal.ofReal (radialConstant * ‖ξ‖) := by
  by_cases h : ξ = 0
  · simp [h, phaseKernel]
  have ha := norm_pos_iff.mpr h
  rw [← Complex.lintegral_comp_polarCoord_symm, polarCoord_target]
  calc
    _ ≤ ∫⁻ p : ℝ × ℝ in Ioi (0 : ℝ) ×ˢ Ioo (-π) π, profile ‖ξ‖ p.1 :=
      setLIntegral_mono' (measurableSet_Ioi.prod measurableSet_Ioo) fun p hp ↦ polar_bound ξ p hp.1
    _ = (∫⁻ r in Ioi 0, profile ‖ξ‖ r) * ENNReal.ofReal (2 * π) := by
      have hp : Measurable (fun p : ℝ × ℝ ↦ profile ‖ξ‖ p.1) :=
        Measurable.ite (measurableSet_le measurable_fst measurable_const) measurable_const (by fun_prop)
      rw [Measure.volume_eq_prod, setLIntegral_prod _ hp.aemeasurable]
      simp_rw [setLIntegral_const, volume_Ioo, sub_neg_eq_add, ← two_mul]
      exact lintegral_mul_const' _ _ ENNReal.ofReal_ne_top
    _ = _ := by
      rw [integral_profile ha, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      unfold radialConstant; ring

end HN.Smoothing
