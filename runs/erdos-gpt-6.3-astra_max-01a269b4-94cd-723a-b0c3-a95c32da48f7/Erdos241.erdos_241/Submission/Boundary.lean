import Mathlib

/-!
# A boundary integral for Dirichlet series

For a function with continuous extension to the closed half-plane after subtracting a
simple pole, integrate along a segment just to the right of the boundary. The integral is
weighted with `k` (of compact support) and modulated by a frequency `x`. The pole's
contribution is computed by Fourier transformation of the one-sided exponential.
-/

open Filter MeasureTheory Set Real Topology
open Complex (I)
open scoped FourierTransform RealInnerProductSpace

namespace Erdos241.LogPrimes
noncomputable section

/-- Modulate by `x` so that Fourier transformation translates by `x`. -/
def wave (x t : ℝ) := Complex.exp (2 * π * I * t * x)
def modulate (k : ℝ → ℂ) (x t : ℝ) := wave x t * k t

def den (η t : ℝ) : ℂ := η + 2 * π * I * t

def line (T η t : ℝ) : ℂ := 1 + T * den η t

@[simp] lemma den_re (η t : ℝ) : (den η t).re = η := by
  simp [den, Complex.mul_re, Complex.mul_im]

@[simp] lemma line_re (T η t : ℝ) : (line T η t).re = 1 + T * η := by
  simp [line, Complex.mul_re]

@[simp] lemma norm_wave (x t : ℝ) : ‖wave x t‖ = 1 := by
  simp [wave, Complex.norm_exp, Complex.mul_re, Complex.mul_im]

lemma continuous_modulate {k : ℝ → ℂ} (hk : Continuous k) (x : ℝ) :
    Continuous (modulate k x) := by unfold modulate wave; fun_prop

lemma compact_modulate {k : ℝ → ℂ} (hc : HasCompactSupport k) (x : ℝ) :
    HasCompactSupport (modulate k x) := hc.mul_left (f := wave x)

lemma fourier_modulate (k : ℝ → ℂ) (x y : ℝ) : 𝓕 (modulate k x) y = 𝓕 k (y-x) := by
  rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul]
  congr 1
  ext1 t
  simp only [smul_eq_mul, modulate, wave, ← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

private def lap (η : ℝ) := (Ioi (0 : ℝ)).indicator (fun y ↦ Complex.exp (-(η : ℂ) * y))

private lemma fourier_lap {η : ℝ} (hη : 0 < η) (t : ℝ) :
    𝓕 (lap η) t = 1 / den η t := by
  have h : (-den η t).re < 0 := by simp [hη]
  have e : (∫ y : ℝ in Ioi 0, Complex.exp (-den η t * y)) = 1 / den η t := by
    rw [integral_exp_mul_complex_Ioi h]
    simp
  rw [← e, ← integral_indicator measurableSet_Ioi, Real.fourier_real_eq_integral_exp_smul]
  congr 1
  ext1 y
  by_cases hy : 0 < y
  · simp only [lap, indicator_of_mem (show y ∈ Ioi (0:ℝ) from hy), smul_eq_mul,
      ← Complex.exp_add, den]
    congr 1
    push_cast
    ring
  · simp [lap, hy]

private lemma integral_pole {η : ℝ} (hη : 0 < η) {g : ℝ → ℂ} (hg : Integrable g) :
    (∫ t : ℝ, (1 / den η t) * g t) =
    ∫ y : ℝ in Ioi 0, Complex.exp (-(η : ℂ) * y) * 𝓕 g y := by
  have hi : Integrable (lap η) := (integrable_indicator_iff measurableSet_Ioi).mpr
    (integrableOn_exp_mul_complex_Ioi (by simpa using hη) _)
  have h : (∫ t : ℝ, 𝓕 (lap η) t * g t) = ∫ y : ℝ, lap η y * 𝓕 g y := by
    simpa using! (VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ ℝ)
      Real.continuous_fourierChar continuous_inner hi hg)
  simp_rw [fourier_lap hη] at h
  rw [h, ← integral_indicator measurableSet_Ioi]
  simp_rw [indicator_mul_left, lap]

private lemma tendsto_pole {k : ℝ → ℂ} (hk : Continuous k) (hc : HasCompactSupport k)
    (hi : Integrable (𝓕 k)) (x : ℝ) :
    Tendsto (fun η ↦ ∫ t : ℝ, (1 / den η t) * modulate k x t)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ y in Ioi (0 : ℝ), 𝓕 k (y - x))) := by
  have hg := (continuous_modulate hk x).integrable_of_hasCompactSupport (compact_modulate hc x)
    (μ := volume)
  let F (η y : ℝ) := Complex.exp (-(η : ℂ) * y) * 𝓕 k (y-x)
  have hlt : Tendsto (fun η ↦ ∫ y : ℝ in Ioi 0, F η y)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ y in Ioi (0 : ℝ), 𝓕 k (y - x))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun y ↦ ‖𝓕 k (y-x)‖) ?_ ?_
      (hi.comp_sub_right x).norm.integrableOn ?_
    · filter_upwards with η
      exact (show Continuous (fun y : ℝ ↦ Complex.exp (-(η : ℂ) * y)) by
        fun_prop).aestronglyMeasurable.mul (hi.comp_sub_right x).integrableOn.aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 0 < y)
      unfold F; rw [norm_mul]
      refine mul_le_of_le_one_left (norm_nonneg _) ?_
      simp [Complex.norm_exp, Complex.mul_re, mul_nonneg hη.le hy.le]
    · filter_upwards with y
      have h : Continuous (fun η : ℝ ↦ F η y) := by unfold F; fun_prop
      simpa [F] using (h.continuousAt.continuousWithinAt (x := 0) (s := Ioi (0 : ℝ))).tendsto
  apply hlt.congr'
  filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
  rw [integral_pole hη hg]
  simp_rw [fourier_modulate, F]

private lemma tendsto_shift {k : ℝ → ℂ} (hk : Continuous k) (hc : HasCompactSupport k)
    (hi : Integrable (𝓕 k)) :
    Tendsto (fun x ↦ ∫ y : ℝ in Ioi 0, 𝓕 k (y - x)) atTop (𝓝 (k 0)) := by
  have he : (∫ y : ℝ, 𝓕 k y) = k 0 := by
    have h := congrFun (hk.fourierInv_fourier_eq (hk.integrable_of_hasCompactSupport hc) hi) 0
    simpa [Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul] using h
  let F (x : ℝ) := (Ioi (-x)).indicator (𝓕 k)
  have h : Tendsto (fun x ↦ ∫ t, F x t) atTop (𝓝 (∫ t, 𝓕 k t)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun t ↦ ‖𝓕 k t‖) ?_ ?_ hi.norm ?_
    · exact Eventually.of_forall fun x ↦ hi.aestronglyMeasurable.indicator measurableSet_Ioi
    · exact Eventually.of_forall fun x ↦ Eventually.of_forall fun t ↦ norm_indicator_le_norm_self _ _
    · filter_upwards with t
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_gt_atTop (-t)] with x hx
      exact (indicator_of_mem (show t ∈ Ioi (-x) from by rw [mem_Ioi]; linarith) _).symm
  rw [← he]
  apply h.congr
  intro x
  rw [← integral_sub_right_eq_self (F x) x, ← integral_indicator measurableSet_Ioi]
  congr 1
  ext1 y
  simp [F, indicator_apply, show -x < y - x ↔ 0 < y by constructor <;> intro <;> linarith]

def sample (W : ℂ → ℂ) (k : ℝ → ℂ) (T η x : ℝ) :=
  ∫ t : ℝ, W (line T η t) * modulate k x t

private lemma tendsto_sample {k : ℝ → ℂ} (hk : Continuous k) (hc : HasCompactSupport k)
    {H : ℂ → ℂ} (hH : ContinuousOn H {s | 1 ≤ s.re}) {T : ℝ} (hT : 0 < T) (x : ℝ) :
    Tendsto (fun η ↦ sample H k T η x) (𝓝[>] (0:ℝ)) (𝓝 (sample H k T 0 x)) := by
  have hC : ContinuousOn (fun η ↦ sample H k T η x) (Ici 0) := by
    unfold sample
    apply continuousOn_integral_of_compact_support hc.isCompact
    · apply ContinuousOn.mul
      · apply hH.comp (f := fun p : ℝ × ℝ ↦ line T p.1 p.2)
        · unfold line den; fun_prop
        · intro p hp
          simp [mul_nonneg hT.le (show 0 ≤ p.1 from hp.1)]
      · exact ((continuous_modulate hk x).comp continuous_snd).continuousOn
    · intro η t _ ht
      simp [modulate, image_eq_zero_of_notMem_tsupport ht]
  exact ((hC 0 (mem_Ici.mpr le_rfl)).mono Ioi_subset_Ici_self).tendsto

private lemma sample_eq {k : ℝ → ℂ} (hk : Continuous k) (hc : HasCompactSupport k)
    {H W : ℂ → ℂ} (hH : ContinuousOn H {s | 1 ≤ s.re})
    (hW : ∀ s : ℂ, 1 < s.re → W s = H s + 1 / (s - 1))
    {T : ℝ} (hT : 0 < T) {η : ℝ} (hη : 0 < η) (x : ℝ) :
    T * sample W k T η x = (T : ℂ) * sample H k T η x +
      ∫ t : ℝ, (1 / den η t) * modulate k x t := by
  have hC : Continuous (H ∘ line T η) := hH.comp_continuous
    (show Continuous (line T η) by unfold line den; fun_prop)
    (fun t ↦ by simp [mul_nonneg hT.le hη.le])
  have hF : Integrable (fun t ↦ H (line T η t) * modulate k x t) :=
    (hC.mul (continuous_modulate hk x)).integrable_of_hasCompactSupport
      ((compact_modulate hc x).mul_left (f := H ∘ line T η))
  have hden : ∀ t, den η t ≠ 0 := by
    intro t h
    exact hη.ne' (by rw [← den_re η t, h]; rfl)
  have hD : Continuous (fun t ↦ 1 / den η t) :=
    continuous_const.div (show Continuous (den η) by unfold den; fun_prop) hden
  have hG : Integrable (fun t ↦ (1 / den η t) * modulate k x t) :=
    (hD.mul (continuous_modulate hk x)).integrable_of_hasCompactSupport
      ((compact_modulate hc x).mul_left (f := fun t ↦ 1 / den η t))
  unfold sample
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hF.const_mul (T : ℂ)) hG]
  congr 1
  ext1 t
  rw [hW _ (by simp [mul_pos hT hη]), line, add_sub_cancel_left]
  have hn : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT.ne'
  field_simp [hden]

private lemma tendsto_oscillation (k : ℝ → ℂ) (H : ℂ → ℂ) (T : ℝ) :
    Tendsto (sample H k T 0) atTop (𝓝 0) := by
  let g := fun t ↦ H (line T 0 t) * k t
  have h := ((Real.zero_at_infty_fourier g).mono_left atBot_le_cocompact).comp
    tendsto_neg_atTop_atBot
  apply h.congr
  intro x
  change 𝓕 g (-x) = _
  rw [Real.fourier_real_eq_integral_exp_smul, sample]
  congr 1
  ext1 t
  dsimp [g, modulate, wave, smul_eq_mul]
  push_cast
  rw [show -(2 : ℂ) * ↑π * ↑t * -↑x * I = 2 * ↑π * I * ↑t * ↑x by ring]
  ring

/-- For all sufficiently high modulation frequencies the integral detects the pole. -/
theorem eventually_sample_pos {k : ℝ → ℂ} (hk : Continuous k) (hc : HasCompactSupport k)
    (hi : Integrable (𝓕 k)) (h0 : 0 < (k 0).re)
    {H W : ℂ → ℂ} (hH : ContinuousOn H {s | 1 ≤ s.re})
    (hW : ∀ s : ℂ, 1 < s.re → W s = H s + 1 / (s - 1))
    {T : ℝ} (hT : 0 < T) :
    ∀ᶠ x in atTop, ∃ η, 0 < η ∧ 0 < (sample W k T η x).re := by
  let b := fun x ↦ (T : ℂ) * sample H k T 0 x + ∫ y in Ioi (0 : ℝ), 𝓕 k (y - x)
  have hb : Tendsto b atTop (𝓝 (k 0)) := by
    simpa only [mul_zero, zero_add] using
      ((tendsto_oscillation k H T).const_mul (T : ℂ)).add (tendsto_shift hk hc hi)
  filter_upwards [(Complex.continuous_re.tendsto _ |>.comp hb).eventually (lt_mem_nhds h0)]
    with x (hx : 0 < (b x).re)
  have hx' : Tendsto (fun η ↦ (T : ℂ) * sample W k T η x) (𝓝[>] (0:ℝ)) (𝓝 (b x)) := by
    apply (((tendsto_sample hk hc hH hT x).const_mul (T : ℂ)).add
      (tendsto_pole hk hc hi x)).congr'
    filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
    exact (sample_eq hk hc hH hW hT hη x).symm
  obtain ⟨η, hη, h⟩ := (Eventually.and (eventually_mem_nhdsWithin (s := Ioi (0 : ℝ)))
    ((Complex.continuous_re.tendsto _ |>.comp hx').eventually (lt_mem_nhds hx))).exists
  refine ⟨η, hη, ?_⟩
  change 0 < ((T : ℂ) * sample W k T η x).re at h
  simpa [Complex.mul_re, hT, mul_pos_iff_of_pos_left] using h

end
end Erdos241.LogPrimes
