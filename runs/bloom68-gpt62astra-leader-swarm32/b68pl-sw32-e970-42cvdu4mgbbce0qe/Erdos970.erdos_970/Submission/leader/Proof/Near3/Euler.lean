import Submission.Proof.Near3.Laplace

/-! Euler–Mascheroni identification of the exponential-integral normalization. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

noncomputable section
namespace LSGlob
open MeasureTheory Set Filter Real
open scoped Topology

lemma integral_euler : (∫x in Ioi (0:ℝ), Real.log x*Real.exp (-x)) = -Real.eulerMascheroniConstant := by
  have heq : Complex.Gamma =ᶠ[𝓝 1] Complex.GammaIntegral := by
    filter_upwards [(Complex.continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds (by norm_num : (1:ℂ) ∈ {z:ℂ | 0<z.re})] with z hz
    exact Complex.Gamma_eq_integral hz
  have hd := (Complex.hasDerivAt_GammaIntegral (s:=1) (by norm_num)).congr_of_eventuallyEq heq
  have hh := hd.unique Complex.hasDerivAt_Gamma_one
  simpa only [sub_self,Complex.cpow_zero,one_mul,←Complex.ofReal_mul,integral_complex_ofReal,←Complex.ofReal_neg,Complex.ofReal_inj] using hh

private lemma eulerInt : IntegrableOn (fun x:ℝ => log x*exp (-x)) (Ioi (0:ℝ)) :=
  Integrable.of_integral_ne_zero (by rw [integral_euler]; linarith [one_half_lt_eulerMascheroniConstant])
private lemma eulerTail {s:ℝ} (hs : 0< s) :
    log s*exp (-s)+(∫x in Ioi s, exp (-x)/x) = ∫x in Ioi s, log x*exp (-x) := by
  let h x := log x*exp (-x)
  have h0 : IntegrableOn h (Ioi s) := eulerInt.mono_set (Ioi_subset_Ioi hs.le)
  have he : IntegrableOn (fun x:ℝ => exp (-x)) (Ioi s) := by simpa only [neg_one_mul] using integrableOn_exp_mul_Ioi (a:=-1) (by norm_num) s
  have hi : IntegrableOn (fun x:ℝ => exp (-x)/x) (Ioi s) := by
    refine (he.mul_const s⁻¹).mono' (((Real.continuous_exp.comp continuous_neg).measurable.div measurable_id).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with x hx
    rw [Real.norm_eq_abs,abs_of_pos (div_pos (exp_pos _) (hs.trans hx.out)),div_eq_mul_inv]; gcongr; exact hx.le
  have hD (x:ℝ) (hx : x∈Ioi s) : HasDerivAt h (exp (-x)/x-h x) x := by
    convert (Real.hasDerivAt_log (hs.trans hx.out).ne').mul ((hasDerivAt_id x).neg.exp) using 1
    all_goals first | rfl | (dsimp [h]; ring)
  have hInf : Tendsto h atTop (𝓝 0) := by
    apply squeeze_zero' (g:=fun x:ℝ => x*exp (-x))
    · filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx using mul_nonneg (log_nonneg hx) (exp_pos _).le
    · filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx using mul_le_mul_of_nonneg_right ((log_le_sub_one_of_pos (by linarith : 0<x)).trans (by linarith)) (exp_pos _).le
    · simpa only [Real.rpow_one,neg_one_mul] using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 1 zero_lt_one
  have hI := integral_Ioi_of_hasDerivAt_of_tendsto (f:=h) (f':=fun x:ℝ => exp (-x)/x-h x) (a:=s)
    (((Real.continuousAt_log hs.ne').mul (Real.continuous_exp.comp continuous_neg).continuousAt).continuousWithinAt)
    hD (hi.sub h0) hInf
  rw [integral_sub hi h0, zero_sub] at hI
  change _ - (∫x in Ioi s, log x*exp (-x)) = -(log s*exp (-s)) at hI
  linarith only [hI]

private lemma tail_limit : Tendsto (fun s:ℝ => ∫x in Ioi s, log x*exp (-x)) (𝓝[>] 0) (𝓝 (-eulerMascheroniConstant)) := by
  let g := fun x:ℝ => log x*exp (-x)
  have h : Tendsto (fun s:ℝ => ∫x in Ioi 0, (Ioi s).indicator g x) (𝓝[>] 0) (𝓝 (∫x in Ioi (0:ℝ),g x)) := by
    apply tendsto_integral_filter_of_dominated_convergence (μ:=volume.restrict (Ioi 0)) (fun x=>‖g x‖)
    · apply Eventually.of_forall; intro s; exact eulerInt.aestronglyMeasurable.indicator measurableSet_Ioi
    · apply Eventually.of_forall; intro s; apply ae_of_all; intro x; by_cases hx:x∈Ioi s <;> simp [hx]
    · exact eulerInt.norm
    · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with x hx
      apply tendsto_const_nhds.congr'; filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show 0<x from hx))] with s hs
      simp [show x∈Ioi s from hs.out]
  change Tendsto _ _ (𝓝 (∫x in Ioi (0:ℝ),log x*exp (-x))) at h; rw [integral_euler] at h; apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [setIntegral_indicator measurableSet_Ioi,inter_eq_right.mpr (Ioi_subset_Ioi (show 0≤ s from hs.out.le))]

private lemma error_limit : Tendsto (fun s:ℝ => log s*(1-exp (-s))) (𝓝[>] 0) (𝓝 0) := by
  have h := tendsto_log_mul_rpow_nhdsGT_zero (r:=1) zero_lt_one
  have hh : Tendsto (fun s:ℝ => log s*s) (𝓝[>] 0) (𝓝 0) := by simpa only [Real.rpow_one] using h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hh tendsto_const_nhds
  · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0:ℝ)<1))] with s hs hs'
    have he := add_one_le_exp (-s); exact mul_le_mul_of_nonpos_left (by linarith) (log_nonpos hs.out.le hs'.le)
  · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0:ℝ)<1))] with s hs hs'
    exact mul_nonpos_of_nonpos_of_nonneg (log_nonpos hs.out.le hs'.le) (sub_nonneg.mpr (exp_le_one_iff.mpr (by linarith only [hs.out])))

/-- The common limit of the unscaled linear sieve profiles is the classical Mertens constant
`exp (-Real.eulerMascheroniConstant)` for the prime product times its log. -/
theorem constant_eq_euler : constant=exp (-eulerMascheroniConstant) := by
  have hlog : Tendsto (fun s:ℝ => log s + ∫x in Ioi (1:ℝ), exp (-s*x)/x) (𝓝[>] 0) (𝓝 (-eulerMascheroniConstant)) := by
    have hh := tail_limit.add error_limit
    simp only [add_zero] at hh; apply hh.congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    let g x := exp (-x)/x
    have hi := integral_comp_mul_left_Ioi' g 1 hs
    rw [mul_one,smul_eq_mul] at hi
    have hk : (∫x in Ioi (1:ℝ), exp (-s*x)/x) = ∫x in Ioi s, g x := by
      rw [←hi,←integral_const_mul]; apply integral_congr_ae; apply ae_of_all; intro x
      dsimp [g]; rw [neg_mul]; field_simp [show s≠0 from hs.out.ne']
    rw [hk,←eulerTail hs]; dsimp [g]; ring
  have hex := (Real.continuous_exp.tendsto _).comp hlog
  refine tendsto_nhds_unique laplace_limit (hex.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with s hs; dsimp only [Function.comp_def]; rw [Real.exp_add,Real.exp_log hs]

end LSGlob
#print axioms LSGlob.constant_eq_euler
