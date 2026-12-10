import Submission.Tauberian.Kernel

/-!
# Removing Fourier smoothing from a bounded slowly decreasing function

The monotonicity input is the one satisfied by `exp(-t) A(exp t)` for a
nondecreasing summatory function `A`.  The kernels are constructed in `Kernel`.
-/

noncomputable section

namespace Erdos241.Tauberian

open Filter MeasureTheory
open scoped Topology FourierTransform

/-- A translated probability-kernel average. -/
def kernelMean (b : ℝ → ℝ) (K : BandlimitedKernel) (T : ℝ) : ℝ :=
  ∫ u : ℝ, b (T + u) * K u

lemma kernelMean_integrable {b : ℝ → ℝ} (hb : Measurable b) (hb0 : ∀ t, 0 ≤ b t)
    {C : ℝ} (hbC : ∀ t, b t ≤ C) (K : BandlimitedKernel) (T : ℝ) :
    Integrable (fun u : ℝ ↦ b (T + u) * K u) := by
  apply K.integrable.bdd_mul (c := C)
    (hb.comp (measurable_const.add measurable_id)).aestronglyMeasurable
  filter_upwards [] with u
  simpa only [Function.comp_apply, Pi.add_apply, id_eq, Real.norm_eq_abs,
    abs_of_nonneg (hb0 _)] using hbC (T + u)

lemma BandlimitedKernel.mass_le_one (K : BandlimitedKernel) (s : Set ℝ) :
    (∫ u : ℝ in s, K u) ≤ 1 := by
  rw [← K.integral_eq_one]
  exact setIntegral_le_integral K.integrable (Filter.Eventually.of_forall K.nonneg)

lemma kernelMean_lower_bound {b : ℝ → ℝ} (hb : Measurable b) (hb0 : ∀ t, 0 ≤ b t)
    {C : ℝ} (hbC : ∀ t, b t ≤ C)
    (hslow : ∀ t h : ℝ, 0 ≤ h → Real.exp (-h) * b t ≤ b (t + h))
    (K : BandlimitedKernel) (T d : ℝ) :
    Real.exp (-d) * b T * (∫ u : ℝ in Set.Icc 0 d, K u) ≤ kernelMean b K T := by
  have hi := kernelMean_integrable hb hb0 hbC K T
  calc
    _ = ∫ u : ℝ in Set.Icc 0 d, (Real.exp (-d) * b T) * K u :=
      (integral_const_mul _ _).symm
    _ ≤ ∫ u : ℝ in Set.Icc 0 d, b (T + u) * K u := by
      apply setIntegral_mono_on (K.integrable.const_mul _).integrableOn hi.integrableOn
        measurableSet_Icc
      intro u hu
      apply mul_le_mul_of_nonneg_right _ (K.nonneg u)
      exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hu.2))
        (hb0 T)).trans (hslow T u hu.1)
    _ ≤ kernelMean b K T :=
      setIntegral_le_integral hi (Filter.Eventually.of_forall fun u ↦ mul_nonneg (hb0 _) (K.nonneg u))

lemma slowDecrease_backward_bound {b : ℝ → ℝ} (hb0 : ∀ t, 0 ≤ b t)
    (hslow : ∀ t h : ℝ, 0 ≤ h → Real.exp (-h) * b t ≤ b (t + h))
    {T d u : ℝ} (hu : u ∈ Set.Icc (-d) 0) :
    b (T + u) ≤ Real.exp d * b T := by
  have hh := hslow (T + u) (-u) (neg_nonneg.mpr hu.2)
  simp only [neg_neg, add_neg_cancel_right] at hh
  calc
    b (T + u) = Real.exp (-u) * (Real.exp u * b (T + u)) := by
      rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    _ ≤ Real.exp (-u) * b T :=
      mul_le_mul_of_nonneg_left hh (Real.exp_pos _).le
    _ ≤ Real.exp d * b T :=
      mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith [hu.1])) (hb0 T)

lemma kernelMean_upper_bound {b : ℝ → ℝ} (hb : Measurable b) (hb0 : ∀ t, 0 ≤ b t)
    {C : ℝ} (hbC : ∀ t, b t ≤ C)
    (hslow : ∀ t h : ℝ, 0 ≤ h → Real.exp (-h) * b t ≤ b (t + h))
    (K : BandlimitedKernel) (T d : ℝ) {η : ℝ}
    (hmass : 1 - η < ∫ u : ℝ in Set.Icc (-d) 0, K u) :
    kernelMean b K T ≤ Real.exp d * b T + C * η := by
  have hC0 : 0 ≤ C := (hb0 0).trans (hbC 0)
  have hi := kernelMean_integrable hb hb0 hbC K T
  let m := ∫ u : ℝ in Set.Icc (-d) 0, K u
  have hmc : (∫ u : ℝ in (Set.Icc (-d) 0)ᶜ, K u) = 1 - m := by
    have h := integral_add_compl (s := Set.Icc (-d) 0) measurableSet_Icc K.integrable
    rw [K.integral_eq_one] at h
    dsimp [m]
    linarith
  have hm1 : m ≤ 1 := K.mass_le_one _
  calc
    kernelMean b K T =
        (∫ u : ℝ in Set.Icc (-d) 0, b (T + u) * K u) +
        ∫ u : ℝ in (Set.Icc (-d) 0)ᶜ, b (T + u) * K u :=
      (integral_add_compl measurableSet_Icc hi).symm
    _ ≤ (∫ u : ℝ in Set.Icc (-d) 0, (Real.exp d * b T) * K u) +
        ∫ u : ℝ in (Set.Icc (-d) 0)ᶜ, C * K u := by
      apply add_le_add
      · apply setIntegral_mono_on hi.integrableOn (K.integrable.const_mul _).integrableOn
          measurableSet_Icc
        intro u hu
        exact mul_le_mul_of_nonneg_right (slowDecrease_backward_bound hb0 hslow hu) (K.nonneg _)
      · apply setIntegral_mono_on hi.integrableOn (K.integrable.const_mul _).integrableOn
          measurableSet_Icc.compl
        intro u _
        exact mul_le_mul_of_nonneg_right (hbC _) (K.nonneg _)
    _ = Real.exp d * b T * m + C * (1 - m) := by
      rw [integral_const_mul, integral_const_mul, hmc]
    _ ≤ Real.exp d * b T + C * η := by
      have h₁ := mul_le_mul_of_nonneg_left hm1 (mul_nonneg (Real.exp_pos d).le (hb0 T))
      have h₂ := mul_le_mul_of_nonneg_left (show 1 - m ≤ η by linarith) hC0
      nlinarith

/-- Bounded monotone-summatory unsmoothing.  Kernel concentration is a proved
construction, not a hypothesis of this result. -/
theorem tendsto_of_kernelMeans {b : ℝ → ℝ} (hb : Measurable b) (hb0 : ∀ t, 0 ≤ b t)
    {C : ℝ} (hbC : ∀ t, b t ≤ C)
    (hslow : ∀ t h : ℝ, 0 ≤ h → Real.exp (-h) * b t ≤ b (t + h))
    (hmean : ∀ K : BandlimitedKernel, Tendsto (kernelMean b K) atTop (𝓝 1)) :
    Tendsto b atTop (𝓝 1) := by
  apply tendsto_order.mpr
  constructor
  · intro x hx
    have hlim : Tendsto (fun d : ℝ ↦ Real.exp d * x) (𝓝[>] 0) (𝓝 x) := by
      simpa using (Real.continuous_exp.continuousAt.tendsto.mul_const x).mono_left
        (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
    obtain ⟨d, hd, hdx⟩ := (Filter.Eventually.and
      (self_mem_nhdsWithin : ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < d)
      (hlim.eventually_lt_const hx)).exists
    obtain ⟨η, hη, hηsmall⟩ := exists_pos_mul_lt (sub_pos.mpr hdx) C
    obtain ⟨K, hK⟩ := exists_bandlimitedKernel_mass (a := -d) (b := 0) (by linarith) hη
    have hlt : Real.exp d * x + C * η < 1 := by linarith
    filter_upwards [(hmean K).eventually_const_lt hlt] with T hT
    have hbound := kernelMean_upper_bound hb hb0 hbC hslow K T d hK
    exact (mul_lt_mul_iff_of_pos_left (Real.exp_pos d)).mp (by linarith)
  · intro y hy
    have hlim : Tendsto (fun d : ℝ ↦ Real.exp (-d) * y) (𝓝[>] 0) (𝓝 y) := by
      have hc : Continuous (fun d : ℝ ↦ Real.exp (-d) * y) := by fun_prop
      simpa using hc.continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
    obtain ⟨d, hd, hdy⟩ := (Filter.Eventually.and
      (self_mem_nhdsWithin : ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < d)
      (hlim.eventually_const_lt hy)).exists
    let A : ℝ := Real.exp (-d) * y
    have hA1 : 1 < A := hdy
    have hA0 : 0 < A := zero_lt_one.trans hA1
    have hη : 0 < 1 - 1 / A := sub_pos.mpr ((div_lt_one hA0).mpr hA1)
    obtain ⟨K, hK⟩ := exists_bandlimitedKernel_mass (a := 0) (b := d) hd hη
    let m : ℝ := ∫ u : ℝ in Set.Icc 0 d, K u
    have hm : 1 / A < m := by simpa only [sub_sub_cancel] using hK
    have hm0 : 0 < m := (one_div_pos.mpr hA0).trans hm
    have hcut : 1 < A * m := by
      have h := (div_lt_iff₀ hA0).mp hm
      simpa only [mul_comm] using h
    filter_upwards [(hmean K).eventually_lt_const hcut] with T hT
    apply (mul_lt_mul_iff_of_pos_left (mul_pos (Real.exp_pos (-d)) hm0)).mp
    calc
      (Real.exp (-d) * m) * b T = Real.exp (-d) * b T * m := by ring
      _ ≤ kernelMean b K T := kernelMean_lower_bound hb hb0 hbC hslow K T d
      _ < A * m := hT
      _ = (Real.exp (-d) * m) * y := by dsimp [A]; ring

end Erdos241.Tauberian
