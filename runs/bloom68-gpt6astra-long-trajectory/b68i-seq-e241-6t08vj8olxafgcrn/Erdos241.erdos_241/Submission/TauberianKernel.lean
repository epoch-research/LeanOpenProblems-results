import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Positive band-limited kernels

A smooth compactly supported frequency bump is autocorrelated. Its Fourier
transform is nonnegative, and Plancherel supplies a positive normalizing mass.
Dilation then permits concentration on any prescribed neighborhood of zero.
-/

noncomputable section

open Filter MeasureTheory Set Complex
open scoped Topology FourierTransform SchwartzMap Convolution ComplexConjugate ContDiff

namespace Tauberian

/-- An integrable nonnegative kernel of mass one with an integrable compactly
supported frequency representation. -/
structure BandlimitedKernel where
  frequency : ℝ → ℂ
  time : ℝ → ℝ
  frequency_integrable : Integrable frequency
  frequency_compact : HasCompactSupport frequency
  time_integrable : Integrable time
  fourier_eq : ∀ t, 𝓕 frequency t = (time t : ℂ)
  nonneg : ∀ t, 0 ≤ time t
  mass_one : ∫ t, time t = 1

lemma fourier_conj_reflect (f : ℝ → ℂ) (x : ℝ) :
    𝓕 (fun t ↦ conj (f (-t))) x = conj (𝓕 f x) := by
  simp only [Real.fourier_real_eq, Circle.smul_def, smul_eq_mul]
  rw [← integral_conj]
  rw [← integral_neg_eq_self (fun t : ℝ ↦ (𝐞 (-(t * x)) : ℂ) * conj (f (-t)))]
  apply integral_congr_ae
  filter_upwards with t
  simp only [neg_mul, neg_neg, map_mul, ← Circle.coe_inv_eq_conj,
    ← AddChar.map_neg_eq_inv]

lemma integrable_norm_sq_schwartz (f : 𝓢(ℝ, ℂ)) :
    Integrable (fun x ↦ ‖f x‖ ^ 2) := by
  simpa only [pow_two] using f.integrable.norm.mul_bdd
    f.continuous.norm.aestronglyMeasurable
    (ae_of_all _ fun x ↦ by simpa using f.norm_le_seminorm ℝ x)

set_option maxHeartbeats 800000 in
/-- A positive band-limited kernel exists; the construction uses no Tauberian input. -/
theorem exists_bandlimitedKernel : Nonempty BandlimitedKernel := by
  let bump : ContDiffBump (0 : ℝ) :=
    { rIn := 1, rOut := 2, rIn_pos := by norm_num, rIn_lt_rOut := by norm_num }
  let f₀ : ℝ → ℂ := fun x ↦ (bump x : ℂ)
  have hf₀c : HasCompactSupport f₀ := bump.hasCompactSupport.comp_left Complex.ofReal_zero
  have hf₀s : ContDiff ℝ ∞ f₀ := by
    exact Complex.ofRealCLM.contDiff.comp bump.contDiff
  let f : 𝓢(ℝ, ℂ) := hf₀c.toSchwartzMap hf₀s
  have hf0 : f 0 = 1 := by
    change (bump 0 : ℂ) = 1
    rw [bump.one_of_mem_closedBall (by simp [bump])]
    rfl
  let g : ℝ → ℂ := fun t ↦ conj (f (-t))
  have hgc : HasCompactSupport g :=
    (hf₀c.comp_homeomorph (Homeomorph.neg ℝ)).comp_left (map_zero _)
  have hgcont : Continuous g := Complex.continuous_conj.comp (f.continuous.comp continuous_neg)
  have hgi : Integrable g := hgcont.integrable_of_hasCompactSupport hgc
  let q : ℝ → ℂ := f ⋆[ContinuousLinearMap.mul ℂ ℂ] g
  have hqc : HasCompactSupport q := hf₀c.convolution _ hgc
  have hqi : Integrable q := f.integrable.integrable_convolution _ hgi
  have hqF (t : ℝ) : 𝓕 q t = (‖𝓕 f t‖ ^ 2 : ℝ) := by
    rw [Real.fourier_mul_convolution_eq f.integrable hgi, fourier_conj_reflect,
      Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rfl
  let A : ℝ := ∫ t, ‖f t‖ ^ 2
  have hAc : HasCompactSupport (fun t ↦ ‖f t‖ ^ 2) :=
    hf₀c.norm.comp_left (g := fun r : ℝ ↦ r ^ 2) (by norm_num)
  have hA : 0 < A :=
    (f.continuous.norm.pow 2).integral_pos_of_hasCompactSupport_nonneg_nonzero (x := 0) hAc
      (fun _ ↦ sq_nonneg _) (by simp [hf0])
  refine ⟨{
    frequency := fun t ↦ q t / (A : ℂ)
    time := fun t ↦ ‖𝓕 f t‖ ^ 2 / A
    frequency_integrable := hqi.div_const _
    frequency_compact := hqc.comp_left (g := fun z : ℂ ↦ z / (A : ℂ)) (by simp)
    time_integrable := (integrable_norm_sq_schwartz (𝓕 f)).div_const _
    fourier_eq := ?_
    nonneg := fun t ↦ div_nonneg (sq_nonneg _) hA.le
    mass_one := ?_
  }⟩
  · intro t
    rw [Real.fourier_real_eq]
    simp only [Circle.smul_def, smul_eq_mul, ← mul_div_assoc, integral_div]
    change (∫ a : ℝ, 𝐞 (-(a * t)) • q a) / (A : ℂ) = _
    rw [← Real.fourier_real_eq, hqF, Complex.ofReal_div]
  · rw [integral_div, SchwartzMap.integral_norm_sq_fourier]
    exact div_self hA.ne'

/-- Fourier scaling with the normalization used for concentrating kernels. -/
lemma fourier_comp_div (φ : ℝ → ℂ) {c : ℝ} (hc : 0 < c) (t : ℝ) :
    𝓕 (fun ξ ↦ φ (ξ / c)) t = (c : ℂ) * 𝓕 φ (c * t) := by
  rw [Real.fourier_real_eq]
  have heq : (fun ξ : ℝ ↦ 𝐞 (-(ξ * t)) • φ (ξ / c)) =
      (fun ξ : ℝ ↦ (fun u : ℝ ↦ 𝐞 (-(u * (c * t))) • φ u) (ξ / c)) := by
    funext ξ
    congr 2
    field_simp
  rw [heq]
  simpa only [Real.fourier_real_eq, abs_of_pos hc, Complex.real_smul, smul_eq_mul] using
    Measure.integral_comp_div (fun u : ℝ ↦ 𝐞 (-(u * (c * t))) • φ u) c

namespace BandlimitedKernel

lemma fourier_integrable (K : BandlimitedKernel) : Integrable (𝓕 K.frequency) := by
  rw [show 𝓕 K.frequency = fun t ↦ (K.time t : ℂ) from funext K.fourier_eq]
  exact K.time_integrable.ofReal

/-- The dilation `c K(c t)` retains positivity, mass one, and compact frequency support. -/
def rescale (K : BandlimitedKernel) (c : ℝ) (hc : 0 < c) : BandlimitedKernel where
  frequency ξ := K.frequency (ξ / c)
  time t := c * K.time (c * t)
  frequency_integrable := K.frequency_integrable.comp_div hc.ne'
  frequency_compact := by
    simpa only [div_eq_mul_inv, smul_eq_mul, mul_comm] using
      K.frequency_compact.comp_smul (inv_ne_zero hc.ne')
  time_integrable := (K.time_integrable.comp_mul_left' hc.ne').const_mul c
  fourier_eq t := by rw [fourier_comp_div _ hc, K.fourier_eq, Complex.ofReal_mul]
  nonneg t := mul_nonneg hc.le (K.nonneg _)
  mass_one := by
    rw [integral_const_mul, Measure.integral_comp_mul_left, K.mass_one, smul_eq_mul,
      abs_of_pos (inv_pos.mpr hc), mul_one, mul_inv_cancel₀ hc.ne']

lemma rescale_tail (K : BandlimitedKernel) (c : ℝ) (hc : 0 < c) (h : ℝ) :
    (∫ t in (Icc (-h) h)ᶜ, (K.rescale c hc).time t) =
      ∫ u, ((fun v : ℝ ↦ v / c) ⁻¹' (Icc (-h) h)ᶜ).indicator K.time u := by
  classical
  rw [← integral_indicator measurableSet_Icc.compl]
  have heq : ((Icc (-h) h)ᶜ).indicator (K.rescale c hc).time =
      fun t ↦ c * (((fun v : ℝ ↦ v / c) ⁻¹' (Icc (-h) h)ᶜ).indicator K.time) (c * t) := by
    funext t
    simp only [indicator_apply, mem_preimage, mul_div_cancel_left₀ _ hc.ne']
    split_ifs <;> simp [rescale]
  rw [heq, integral_const_mul, Measure.integral_comp_mul_left, smul_eq_mul,
    abs_of_pos (inv_pos.mpr hc), ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]

lemma tendsto_rescale_tail (K : BandlimitedKernel) {h : ℝ} (hh : 0 < h) :
    Tendsto (fun c : ℝ ↦
      ∫ u, ((fun v : ℝ ↦ v / c) ⁻¹' (Icc (-h) h)ᶜ).indicator K.time u)
      atTop (𝓝 0) := by
  classical
  have H := tendsto_integral_filter_of_dominated_convergence
    (μ := volume) (l := atTop)
    (F := fun c : ℝ ↦ ((fun v : ℝ ↦ v / c) ⁻¹' (Icc (-h) h)ᶜ).indicator K.time)
    (f := fun _ ↦ (0 : ℝ)) K.time
    (Eventually.of_forall fun c ↦ K.time_integrable.aestronglyMeasurable.indicator
      (measurableSet_Icc.compl.preimage (by fun_prop)))
    (Eventually.of_forall fun c ↦ ae_of_all _ fun u ↦ ?_) K.time_integrable ?_
  · simpa only [integral_zero] using H
  · simp only [indicator_apply, mem_preimage]
    split_ifs
    · exact (Real.norm_of_nonneg (K.nonneg u)).le
    · simpa using K.nonneg u
  · filter_upwards with u
    have hu : Tendsto (fun c : ℝ ↦ u / c) atTop (𝓝 0) := by
      simpa only [div_eq_mul_inv, mul_zero] using tendsto_inv_atTop_zero.const_mul u
    apply tendsto_const_nhds.congr'
    filter_upwards [hu.eventually (Ioo_mem_nhds (show -h < 0 by linarith) hh)] with c hc
    have hc' : u / c ∈ Icc (-h) h := ⟨hc.1.le, hc.2.le⟩
    simp [mem_preimage, hc']

end BandlimitedKernel

/-- The positive band-limited kernels can concentrate arbitrarily much of their
mass in any fixed neighborhood of zero. -/
theorem exists_concentrated_bandlimitedKernel {h η : ℝ} (hh : 0 < h) (hη : 0 < η) :
    ∃ K : BandlimitedKernel, (∫ t in (Icc (-h) h)ᶜ, K.time t) < η := by
  obtain ⟨K⟩ := exists_bandlimitedKernel
  have H := (BandlimitedKernel.tendsto_rescale_tail K hh).eventually (gt_mem_nhds hη)
  obtain ⟨c, hc, hctail⟩ := ((eventually_gt_atTop (0 : ℝ)).and H).exists
  exact ⟨K.rescale c hc, by rwa [K.rescale_tail c hc h]⟩

end Tauberian
