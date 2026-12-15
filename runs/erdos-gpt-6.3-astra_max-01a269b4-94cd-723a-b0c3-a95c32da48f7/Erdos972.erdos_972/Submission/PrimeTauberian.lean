import Submission.PrimeBoundary
import Submission.PrimeKernel
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma

/-! A local Tauberian argument for the logarithmically weighted primes. -/

noncomputable section
namespace Erdos972.Analytic

open Complex Filter MeasureTheory Set
open scoped Topology

private def lamp (u t : ℝ) := (↑(1-t) : ℂ) * osc (u*t)

@[fun_prop] private lemma continuous_lamp : Continuous (Function.uncurry lamp) := by
  unfold Function.uncurry lamp
  fun_prop

private lemma norm_lamp (u t : ℝ) : ‖lamp u t‖ = |1-t| := by
  rw [lamp, norm_mul, norm_osc, mul_one, norm_real, Real.norm_eq_abs]

private lemma lamp_K (u : ℝ) :
    (∫ t in Ioc (0:ℝ) 1, lamp u t).re = K u := by
  have h : IntegrableOn (lamp u) (Ioc 0 1) := by
    apply Continuous.integrableOn_Ioc; unfold lamp; fun_prop
  rw [← reCLM_apply, ← reCLM.integral_comp_comm h, K, intervalIntegral.integral_of_le zero_le_one]
  simp only [reCLM_apply, lamp, osc, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero,
    exp_ofReal_mul_I_re]

private lemma lamp_shift (B Y x t : ℝ) :
    lamp (B*(Y-x)) t = lamp (B*Y) t * osc (-(B*t)*x) := by
  rw [lamp, lamp, mul_assoc (↑(1-t) : ℂ), ← osc_add]
  ring_nf

private def regular (a B Y : ℝ) :=
  ∫ t in Ioc (0:ℝ) 1, lamp (B*Y) t * boundary (max a 0) (B*t)

private def pole (a B Y : ℝ) :=
  ∫ t in Ioc (0:ℝ) 1, lamp (B*Y) t * (1/((a:ℂ) + ↑(B*t)*I))

private lemma regular_cont (B Y : ℝ) : Continuous fun a => regular a B Y := by
  unfold regular
  simp_rw [← intervalIntegral.integral_of_le zero_le_one]
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous _ continuous_const
  have h := continuous_boundary.comp (show Continuous (fun z : ℝ × ℝ => (z.1, B*z.2)) by fun_prop)
  unfold Function.uncurry lamp
  exact Continuous.mul (by fun_prop) h

private lemma regular_int (a B Y : ℝ) :
    IntegrableOn (fun t => lamp (B*Y) t * boundary (max a 0) (B*t)) (Ioc 0 1) := by
  have h := continuous_boundary.comp (show Continuous (fun t : ℝ => (a,B*t)) by fun_prop)
  exact (Continuous.mul (by unfold lamp; fun_prop) h).integrableOn_Ioc

private lemma pole_int {a : ℝ} (ha : 0 < a) (B Y : ℝ) :
    IntegrableOn (fun t : ℝ => lamp (B*Y) t * (1/((a:ℂ) + ↑(B*t)*I))) (Ioc 0 1) := by
  have h (t : ℝ) : (a:ℂ) + ↑(B*t)*I ≠ 0 := by
    intro he
    have := congrArg Complex.re he
    simp at this
    exact ha.ne' this
  apply Continuous.integrableOn_Ioc
  unfold lamp
  fun_prop (disch := exact h _)

def smooth (a B Y : ℝ) := ∑' n, weight a n * K (B*(Y - Real.log n))

lemma smooth_sum {a : ℝ} (ha : 0 < a) (B Y : ℝ) :
    Summable fun n => weight a n * K (B*(Y - Real.log n)) :=
  (weight_sum ha).of_nonneg_of_le (fun _ => mul_nonneg (weight_nonneg _ _) (K_nonneg _))
    (fun _ => mul_le_of_le_one_right (weight_nonneg _ _) (K_le _))

private lemma smooth_eq {a : ℝ} (ha : 0 < a) (B Y : ℝ) :
    smooth a B Y = (regular a B Y).re + (pole a B Y).re := by
  let F (n : ℕ) (t : ℝ) := (weight a n : ℂ)*lamp (B*(Y-Real.log n)) t
  have hF (n : ℕ) : IntegrableOn (F n) (Ioc 0 1) := by
    apply Continuous.integrableOn_Ioc; unfold F lamp; fun_prop
  have h₁ : Summable fun n => ∫ t in Ioc (0:ℝ) 1, ‖F n t‖ := by
    simp only [F, norm_mul, Complex.norm_of_nonneg (weight_nonneg _ _),
      norm_lamp, integral_const_mul]
    exact (weight_sum ha).mul_right _
  have h₂ (t : ℝ) : ∑' n, F n t = lamp (B*Y) t * boundary (max a 0) (B*t) +
      lamp (B*Y) t * (1 / ((a:ℂ) + ↑(B*t)*I)) := by
    rw [max_eq_left ha.le, ← mul_add]
    refine HasSum.tsum_eq (((boundary_sum ha (B*t)).mul_left (lamp (B*Y) t)).congr_fun ?_)
    intro n
    unfold F; rw [lamp_shift, mul_left_comm]
  have h := hasSum_integral_of_summable_integral_norm hF h₁
  simp_rw [h₂] at h
  rw [integral_add (regular_int a B Y) (pole_int ha B Y)] at h
  have h₃ : HasSum (fun n => ∫ t in Ioc (0:ℝ) 1, F n t) (regular a B Y + pole a B Y) := h
  rw [smooth, ← add_re, ← reCLM_apply]
  refine HasSum.tsum_eq ((reCLM.hasSum h₃).congr_fun fun n => ?_)
  simp only [F, integral_const_mul, reCLM_apply, mul_re, ofReal_re, ofReal_im,
    zero_mul, sub_zero, lamp_K]

private lemma decay_osc (a x v : ℝ) :
    exp (-((a:ℂ) + ↑v*I)*x) = (Real.exp (-a*x) : ℂ) * osc (-v*x) := by
  simp only [osc, ofReal_exp, ofReal_mul, ofReal_neg, ← exp_add]
  ring_nf

private lemma pole_eq {a : ℝ} (ha : 0 < a) (B Y : ℝ) :
    (pole a B Y).re = ∫ x in Ioi 0, Real.exp (-a*x) * K (B*(Y-x)) := by
  let F (x t : ℝ) := (Real.exp (-a*x) : ℂ) * lamp (B*(Y-x)) t
  have h₁ : Integrable (Function.uncurry F)
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioc 0 1))) := by
    have h := integrableOn_exp_mul_Ioi (neg_neg_of_pos ha) 0
    have h' : IntegrableOn (fun t : ℝ => |1-t|) (Ioc 0 1) := by
      apply Continuous.integrableOn_Ioc; fun_prop
    refine (Integrable.mul_prod h h').mono' (Continuous.aestronglyMeasurable ?_) ?_
    · unfold Function.uncurry F lamp; fun_prop
    · exact Eventually.of_forall fun z => by
        simp only [Function.uncurry, F, norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le,
          norm_lamp, le_refl]
  have h₂ (t : ℝ) : (∫ x in Ioi (0:ℝ), F x t) =
      lamp (B*Y) t * (1 / ((a:ℂ) + ↑(B*t)*I)) := by
    have he (x : ℝ) : F x t = lamp (B*Y) t * exp (-((a:ℂ) + ↑(B*t)*I)*x) := by
      unfold F; rw [lamp_shift, decay_osc, mul_left_comm]
    simp_rw [he]
    rw [integral_const_mul, integral_exp_mul_complex_Ioi (by simp [ha])]
    rw [ofReal_zero, mul_zero, exp_zero, neg_div_neg_eq]
  unfold pole
  simp_rw [← h₂]
  erw [← integral_integral_swap h₁, ← reCLM_apply,
    ← reCLM.integral_comp_comm h₁.integral_prod_left]
  simp only [Function.uncurry, F, integral_const_mul, reCLM_apply, mul_re, ofReal_re,
    ofReal_im, zero_mul, sub_zero, lamp_K]

private lemma osc_limit (f : ℝ → ℂ) {B : ℝ} (hB : 0 < B) :
    Tendsto (fun Y => ∫ t in Ioc (0:ℝ) 1, osc (B*Y*t) * f t) atTop (𝓝 0) := by
  let g := (Ioc (0:ℝ) 1).indicator f
  have hw : Tendsto (fun Y : ℝ => -(B*Y / (2*Real.pi))) atTop (cocompact ℝ) :=
    (tendsto_neg_atTop_atBot.comp (((tendsto_id.const_mul_atTop hB).atTop_div_const
      (by positivity : 0 < 2*Real.pi)))).mono_right atBot_le_cocompact
  refine ((Real.tendsto_integral_exp_smul_cocompact g).comp hw).congr ?_
  intro Y
  rw [Function.comp_apply, ← integral_indicator measurableSet_Ioc]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  dsimp only
  rw [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul, indicator_mul_right, osc]
  rw [show 2*Real.pi * -(t * -(B*Y/(2*Real.pi))) = B*Y*t by field_simp]

private lemma regular_limit {B : ℝ} (hB : 0 < B) :
    Tendsto (fun Y => (regular 0 B Y).re) atTop (𝓝 0) := by
  have h := osc_limit (fun t => (↑(1-t) : ℂ) * boundary (max 0 0) (B*t)) hB
  have h₀ : Tendsto (fun Y => regular 0 B Y) atTop (𝓝 0) := by
    refine h.congr fun Y => integral_congr_ae (Eventually.of_forall fun t => ?_)
    dsimp only
    rw [lamp]
    ring
  exact continuous_re.continuousAt.tendsto.comp h₀

private lemma pole_limit {B : ℝ} (hB : 0 < B) (Y : ℝ) :
    Tendsto (fun a => (pole a B Y).re) (𝓝[>] 0) (𝓝 (∫ u in Iio Y, K (B*u))) := by
  have h₀ : Integrable (fun x => K (B*(Y-x))) :=
    (K_integrable.comp_mul_left' hB.ne').comp_sub_left Y
  have he : (∫ u in Iio Y, K (B*u)) = ∫ x in Ioi 0, K (B*(Y-x)) := by
    rw [← integral_indicator measurableSet_Iio, ← integral_indicator measurableSet_Ioi,
      ← integral_sub_left_eq_self _ _ Y]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [indicator_apply, mem_Iio, mem_Ioi, sub_lt_self_iff]
  rw [he]
  refine Tendsto.congr' (f₁ := fun a => ∫ x in Ioi 0, Real.exp (-a*x) * K (B*(Y-x))) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with a ha using (pole_eq ha B Y).symm
  refine tendsto_integral_filter_of_dominated_convergence (fun x => K (B*(Y-x)))
    (Eventually.of_forall fun a => Continuous.aestronglyMeasurable (by fun_prop)) ?_
    h₀.integrableOn ?_
  · filter_upwards [self_mem_nhdsWithin] with a ha
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (K_nonneg _))]
    exact mul_le_of_le_one_left (K_nonneg _) (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (le_of_lt ha)) (le_of_lt hx)))
  · refine Eventually.of_forall fun x => tendsto_nhdsWithin_of_tendsto_nhds ?_
    have h : Continuous (fun a => Real.exp (-a*x) * K (B*(Y-x))) := by fun_prop
    simpa using h.tendsto 0

/-- Abel limit of the smoothed prime mass at height `Y`. -/
def profile (B Y : ℝ) := (regular 0 B Y).re + ∫ u in Iio Y, K (B*u)

theorem smooth_limit {B : ℝ} (hB : 0 < B) (Y : ℝ) :
    Tendsto (fun a => smooth a B Y) (𝓝[>] 0) (𝓝 (profile B Y)) := by
  have h := continuous_re.comp (regular_cont B Y)
  refine ((tendsto_nhdsWithin_of_tendsto_nhds (h.tendsto 0)).add (pole_limit hB Y)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with a ha using (smooth_eq ha B Y).symm

theorem profile_limit {B : ℝ} (hB : 0 < B) :
    Tendsto (profile B) atTop (𝓝 (mass / B)) := by
  have h := tendsto_setIntegral_of_monotone (s := Iio)
    (fun _ => measurableSet_Iio) (fun _ _ h => Iio_subset_Iio h)
    (K_integrable.comp_mul_left' hB.ne').integrableOn
  have he : (⋃ Y : ℝ, Iio Y) = univ := by
    ext x
    simp
  rw [he, setIntegral_univ, Measure.integral_comp_mul_left, abs_of_pos (inv_pos.mpr hB),
    smul_eq_mul, mul_comm, ← div_eq_mul_inv] at h
  simpa only [zero_add] using! (regular_limit hB).add h

end Erdos972.Analytic
