import Submission.Tauberian.Fourier

/-!
# Nonnegative bandlimited probability kernels

We square the real Fourier transform of an even smooth bump.  Its frequency
representation is the convolution of two compactly supported smooth functions.
No unproved Fourier-support principle or Tauberian theorem is used.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Erdos241.Tauberian

open Filter MeasureTheory
open scoped Topology FourierTransform Convolution ContDiff ComplexConjugate

lemma conj_phase (u t : ℝ) : conj (phase u t) = phase (-u) t := by
  simp only [phase, ← Complex.exp_conj, frequency,
    map_mul, Complex.conj_ofReal, Complex.conj_I]
  congr 1
  push_cast
  ring

/-- The Fourier transform of a real even function is real.  Integrability is not
needed for this identity, because the Bochner integral is totalized. -/
lemma fourier_ofReal_even_real (f : ℝ → ℝ) (hf : ∀ u, f (-u) = f u) (t : ℝ) :
    (((𝓕 (fun u : ℝ ↦ (f u : ℂ)) t).re : ℝ) : ℂ) =
      𝓕 (fun u : ℝ ↦ (f u : ℂ)) t := by
  apply Complex.conj_eq_iff_re.mp
  rw [fourier_eq_phase, ← integral_conj]
  calc
    (∫ u : ℝ, conj (phase u (-t) * (f u : ℂ))) =
        ∫ u : ℝ, phase (-u) (-t) * (f (-u) : ℂ) := by
      apply integral_congr_ae
      filter_upwards [] with u
      simp [conj_phase, hf]
    _ = ∫ u : ℝ, phase u (-t) * (f u : ℂ) :=
      integral_neg_eq_self (fun u : ℝ ↦ phase u (-t) * (f u : ℂ)) volume

lemma fourier_div_const (f : ℝ → ℂ) (c : ℂ) (t : ℝ) :
    𝓕 (fun u ↦ f u / c) t = 𝓕 f t / c := by
  rw [fourier_eq_phase, fourier_eq_phase, ← integral_div]
  apply integral_congr_ae
  filter_upwards [] with u
  ring

/-- A nonnegative, normalized, integrable real kernel with an explicit
continuous compactly supported frequency representation. -/
structure BandlimitedKernel where
  toFun : ℝ → ℝ
  continuous : Continuous toFun
  integrable : Integrable toFun
  nonneg : ∀ t, 0 ≤ toFun t
  integral_eq_one : ∫ t : ℝ, toFun t = 1
  frequencyTest : ℝ → ℂ
  continuous_frequencyTest : Continuous frequencyTest
  hasCompactSupport_frequencyTest : HasCompactSupport frequencyTest
  fourier_eq : ∀ t, 𝓕 frequencyTest t = (toFun t : ℂ)

instance : CoeFun BandlimitedKernel (fun _ ↦ ℝ → ℝ) := ⟨BandlimitedKernel.toFun⟩

/-- A concrete construction of a bandlimited probability kernel from a bump. -/
def standardKernel : BandlimitedKernel := by
  let h : ContDiffBump (0 : ℝ) := default
  have hc : HasCompactSupport (fun t : ℝ ↦ (h t : ℂ)) :=
    h.hasCompactSupport.comp_left (show (Complex.ofReal 0 : ℂ) = 0 by simp)
  have hd : ContDiff ℝ ∞ (fun t : ℝ ↦ (h t : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp h.contDiff
  let f : SchwartzMap ℝ ℂ := hc.toSchwartzMap hd
  let q : SchwartzMap ℝ ℂ := SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) f f
  have hq : HasCompactSupport (q : ℝ → ℂ) := by
    have heq : (q : ℝ → ℂ) =
        MeasureTheory.convolution (f : ℝ → ℂ) (f : ℝ → ℂ)
          (ContinuousLinearMap.mul ℂ ℂ) volume :=
      funext (SchwartzMap.convolution_apply (ContinuousLinearMap.mul ℂ ℂ) f f)
    rw [heq]
    exact hc.convolution (ContinuousLinearMap.mul ℂ ℂ) hc
  have hreal (t : ℝ) : ((𝓕 f t).re : ℂ) = 𝓕 f t :=
    fourier_ofReal_even_real h h.neg t
  have hsq (t : ℝ) : 𝓕 q t = (((𝓕 f t).re ^ 2 : ℝ) : ℂ) := by
    rw [SchwartzMap.fourier_convolution]
    simp only [SchwartzMap.pairing_apply_apply, ContinuousLinearMap.mul_apply']
    simpa only [pow_two, Complex.ofReal_mul] using congrArg (fun v : ℂ ↦ v * v) (hreal t).symm
  let k : ℝ → ℝ := fun t ↦ (𝓕 q t).re
  have hkcont : Continuous k := Complex.continuous_re.comp (𝓕 q).continuous
  have hkint : Integrable k := (𝓕 q).integrable.re
  have hknonneg (t : ℝ) : 0 ≤ k t := by
    dsimp [k]
    rw [hsq]
    exact_mod_cast sq_nonneg ((𝓕 f t).re)
  have hkreal (t : ℝ) : (k t : ℂ) = 𝓕 q t := by
    simp only [k, hsq, Complex.ofReal_re]
  have hfzero : 𝓕 f (0 : ℝ) = ((∫ u : ℝ, h u : ℝ) : ℂ) := by
    rw [SchwartzMap.fourier_coe, fourier_eq_phase]
    simp [phase, f, integral_complex_ofReal]
  have hkzero : k 0 ≠ 0 := by
    simp only [k, hsq, hfzero, Complex.ofReal_re]
    exact pow_ne_zero _ h.integral_pos.ne'
  have hD : 0 < ∫ t : ℝ, k t :=
    integral_pos_of_integrable_nonneg_nonzero hkcont hkint hknonneg hkzero
  refine
    { toFun := fun t ↦ k t / ∫ u : ℝ, k u
      continuous := hkcont.div_const _
      integrable := hkint.div_const _
      nonneg := fun t ↦ div_nonneg (hknonneg t) hD.le
      integral_eq_one := ?_
      frequencyTest := fun u ↦ q u / ((∫ t : ℝ, k t : ℝ) : ℂ)
      continuous_frequencyTest := q.continuous.div_const _
      hasCompactSupport_frequencyTest := ?_
      fourier_eq := ?_ }
  · rw [integral_div, div_self hD.ne']
  · simpa only [div_eq_mul_inv, Pi.mul_def] using!
      (hq.mul_right (f' := fun _ ↦ ((∫ t : ℝ, k t : ℝ) : ℂ)⁻¹))
  · intro t
    rw [fourier_div_const, Complex.ofReal_div, hkreal]
    rfl

/-- Fourier scaling and modulation, with the Jacobian included. -/
lemma fourier_scale_translate (φ : ℝ → ℂ) {r : ℝ} (hr : 0 < r) (c t : ℝ) :
    𝓕 (fun u : ℝ ↦ phase u c * φ (u / r)) t =
      (r : ℂ) * 𝓕 φ (r * (t - c)) := by
  rw [fourier_eq_phase]
  calc
    (∫ u : ℝ, phase u (-t) * (phase u c * φ (u / r))) =
        ∫ u : ℝ, (fun v ↦ phase v (-(r * (t - c))) * φ v) (u / r) := by
      apply integral_congr_ae
      filter_upwards [] with u
      simp only [← mul_assoc, phase, ← Complex.exp_add]
      congr 2
      dsimp [frequency]
      push_cast
      field_simp [Complex.ofReal_ne_zero.mpr hr.ne']
      ring
    _ = r • ∫ v : ℝ, phase v (-(r * (t - c))) * φ v := by
      simpa only [abs_of_pos hr] using
        (Measure.integral_comp_div (fun v : ℝ ↦ phase v (-(r * (t - c))) * φ v) r)
    _ = (r : ℂ) * 𝓕 φ (r * (t - c)) := by
      rw [fourier_eq_phase, Complex.real_smul]

namespace BandlimitedKernel

/-- Dilation and translation preserve the probability-kernel and bandlimited properties. -/
def scaleTranslate (K : BandlimitedKernel) (r : ℝ) (hr : 0 < r) (c : ℝ) :
    BandlimitedKernel where
  toFun t := r * K (r * (t - c))
  continuous := (K.continuous.comp (by fun_prop)).const_mul r
  integrable := ((K.integrable.comp_mul_left' hr.ne').comp_sub_right c).const_mul r
  nonneg t := mul_nonneg hr.le (K.nonneg _)
  integral_eq_one := by
    rw [integral_const_mul, integral_sub_right_eq_self (fun t ↦ K (r * t)),
      Measure.integral_comp_mul_left, abs_of_pos (inv_pos.mpr hr), smul_eq_mul,
      K.integral_eq_one, mul_one, mul_inv_cancel₀ hr.ne']
  frequencyTest u := phase u c * K.frequencyTest (u / r)
  continuous_frequencyTest := by
    apply Continuous.mul
    · dsimp [phase, frequency]; fun_prop
    · exact K.continuous_frequencyTest.comp (by fun_prop)
  hasCompactSupport_frequencyTest := by
    have h := K.hasCompactSupport_frequencyTest.comp_homeomorph
      (Homeomorph.mulRight₀ r⁻¹ (inv_ne_zero hr.ne'))
    simpa only [Function.comp_def, Homeomorph.coe_mulRight₀, div_eq_mul_inv, Pi.mul_def] using!
      (h.mul_left (f := fun u ↦ phase u c))
  fourier_eq t := by
    rw [fourier_scale_translate _ hr, K.fourier_eq, Complex.ofReal_mul]

@[simp] lemma scaleTranslate_apply (K : BandlimitedKernel) {r : ℝ} (hr : 0 < r) (c t : ℝ) :
    K.scaleTranslate r hr c t = r * K (r * (t - c)) := rfl

open Classical in
lemma integral_scaleTranslate_set (K : BandlimitedKernel) {r : ℝ} (hr : 0 < r) (c : ℝ)
    {s : Set ℝ} (hs : MeasurableSet s) :
    (∫ t : ℝ in s, K.scaleTranslate r hr c t) =
      ∫ u : ℝ, if u / r + c ∈ s then K u else 0 := by
  let J : ℝ → ℝ := fun u ↦ if u / r + c ∈ s then K u else 0
  rw [← integral_indicator hs]
  calc
    (∫ t : ℝ, s.indicator (K.scaleTranslate r hr c) t) =
        ∫ x : ℝ, s.indicator (K.scaleTranslate r hr c) (x + c) :=
      (integral_add_right_eq_self _ c).symm
    _ = ∫ x : ℝ, r * J (r * x) := by
      apply integral_congr_ae
      filter_upwards [] with x
      simp only [Set.indicator, scaleTranslate_apply, add_sub_cancel_right, J,
        mul_div_cancel_left₀ _ hr.ne']
      split_ifs <;> simp
    _ = ∫ u : ℝ, J u := by
      calc
        _ = r * (r⁻¹ * ∫ u : ℝ, J u) := by
          rw [integral_const_mul]
          congr 1
          simpa only [abs_of_pos (inv_pos.mpr hr), smul_eq_mul] using
            (Measure.integral_comp_mul_left J r)
        _ = _ := by rw [← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]

/-- Concentration of the dilated kernel in every interval containing its center. -/
lemma tendsto_mass_scaleTranslate (K : BandlimitedKernel) {a b c : ℝ}
    (hac : a < c) (hcb : c < b) :
    Tendsto
      (fun r : ℝ ↦ ∫ u : ℝ, if u / r + c ∈ Set.Icc a b then K u else 0)
      atTop (𝓝 1) := by
  rw [← K.integral_eq_one]
  apply tendsto_integral_filter_of_dominated_convergence (fun u ↦ ‖K u‖)
  · filter_upwards [] with r
    apply Measurable.aestronglyMeasurable
    apply Measurable.ite
    · exact measurableSet_Icc.preimage (by fun_prop)
    · exact K.continuous.measurable
    · exact measurable_const
  · filter_upwards [] with r
    filter_upwards [] with u
    split_ifs <;> simp
  · exact K.integrable.norm
  · filter_upwards [] with u
    have ht : Tendsto (fun r : ℝ ↦ u / r + c) atTop (𝓝 c) := by
      simpa only [div_eq_mul_inv, mul_zero, zero_add] using
        (tendsto_inv_atTop_zero.const_mul u).add_const c
    apply tendsto_const_nhds.congr'
    filter_upwards [ht.eventually (Icc_mem_nhds hac hcb)] with r hr
    exact (if_pos hr).symm

end BandlimitedKernel

/-- A nonnegative bandlimited probability kernel can put arbitrarily close to
all its mass inside any prescribed nonempty interval. -/
theorem exists_bandlimitedKernel_mass {a b : ℝ} (hab : a < b) {η : ℝ} (hη : 0 < η) :
    ∃ K : BandlimitedKernel, 1 - η < ∫ t : ℝ in Set.Icc a b, K t := by
  have hac : a < (a + b) / 2 := by linarith
  have hcb : (a + b) / 2 < b := by linarith
  have he := (standardKernel.tendsto_mass_scaleTranslate hac hcb).eventually_const_lt
    (by linarith : 1 - η < 1)
  obtain ⟨r, hr, hmass⟩ := (Filter.Eventually.and (eventually_gt_atTop (0 : ℝ)) he).exists
  refine ⟨standardKernel.scaleTranslate r hr ((a + b) / 2), ?_⟩
  rw [BandlimitedKernel.integral_scaleTranslate_set _ hr _ measurableSet_Icc]
  convert! hmass using 1
  apply integral_congr_ae
  filter_upwards [] with u
  split_ifs <;> rfl

end Erdos241.Tauberian
