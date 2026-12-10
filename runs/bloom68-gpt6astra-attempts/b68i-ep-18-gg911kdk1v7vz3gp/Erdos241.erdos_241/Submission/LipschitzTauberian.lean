import Submission.FourierTauberian

set_option autoImplicit false

/-! # Localization of the compact-frequency Tauberian step

A bounded Lipschitz function is recovered uniformly by dilated band-limited
kernels with a finite first moment. No prime distribution is assumed here.
-/

namespace Erdos241Research.FourierTauberian

open Filter MeasureTheory
open scoped Topology FourierTransform NNReal

lemma fourier_comp_div (φ : ℝ → ℂ) {r : ℝ} (hr : r ≠ 0) (t : ℝ) :
    𝓕 (fun ξ : ℝ ↦ φ (ξ / r)) t = |r| • 𝓕 φ (r * t) := by
  simp only [Real.fourier_real_eq]
  convert Measure.integral_comp_div
    (fun ξ : ℝ ↦ Real.fourierChar (-(ξ * (r * t))) • φ ξ) r using 1
  congr 1
  ext ξ
  congr 2
  field_simp

lemma scaled_pairing (h K : ℝ → ℂ) {r : ℝ} (hr : 0 < r) (T : ℝ) :
    (∫ t : ℝ, h t * (r • K (r * (t - T)))) =
      ∫ v : ℝ, h (T + v / r) * K v := by
  let F : ℝ → ℂ := fun v ↦ h (T + v / r) * K v
  calc
    _ = ∫ t : ℝ, r • F (r * (t - T)) := by
      congr 1
      ext t
      dsimp [F]
      rw [mul_div_cancel_left₀ _ hr.ne']
      simp [add_sub_cancel, mul_left_comm]
    _ = r • ∫ t : ℝ, F (r * (t - T)) := integral_smul r _
    _ = r • ∫ t : ℝ, F (r * t) := by
      rw [integral_sub_right_eq_self (fun t : ℝ ↦ F (r * t)) T]
    _ = r • (|r⁻¹| • ∫ v : ℝ, F v) := by rw [Measure.integral_comp_mul_left]
    _ = _ := by rw [abs_of_pos (inv_pos.mpr hr), smul_smul, mul_inv_cancel₀ hr.ne', one_smul]

lemma norm_scaled_average_sub_le
    {h K : ℝ → ℂ} {C : ℝ} {L : ℝ≥0}
    (hL : LipschitzWith L h) (hb : ∀ t, ‖h t‖ ≤ C)
    (hK : Integrable K) (hK1 : ∫ v : ℝ, K v = 1)
    (hKm : Integrable (fun v : ℝ ↦ ‖v‖ * ‖K v‖))
    {r : ℝ} (hr : 0 < r) (T : ℝ) :
    ‖(∫ v : ℝ, h (T + v / r) * K v) - h T‖ ≤
      (L : ℝ) / r * ∫ v : ℝ, ‖v‖ * ‖K v‖ := by
  have hi : Integrable (fun v : ℝ ↦ h (T + v / r) * K v) := by
    apply hK.bdd_mul
    · exact (hL.continuous.comp (by fun_prop)).aestronglyMeasurable
    · exact ae_of_all _ fun v ↦ hb _
  have hconst : (∫ v : ℝ, h T * K v) = h T := by
    rw [integral_const_mul, hK1, mul_one]
  rw [← hconst, ← integral_sub hi (hK.const_mul (h T))]
  simp_rw [← sub_mul]
  calc
    _ ≤ ∫ v : ℝ, ((L : ℝ) / r) * (‖v‖ * ‖K v‖) := by
      apply norm_integral_le_of_norm_le (hKm.const_mul _)
      filter_upwards [] with v
      rw [norm_mul]
      calc
        _ ≤ ((L : ℝ) * ‖(T + v / r) - T‖) * ‖K v‖ :=
          mul_le_mul_of_nonneg_right (hL.norm_sub_le _ _) (norm_nonneg _)
        _ = _ := by
          rw [add_sub_cancel_left, norm_div, Real.norm_of_nonneg hr.le]
          ring
    _ = _ := integral_const_mul _ _

/-- A normalized band-limited kernel with finite first absolute moment. -/
lemma exists_bandlimited_kernel :
    ∃ (φ : ℝ → ℂ) (R : ℝ), Integrable φ ∧ Integrable (𝓕 φ) ∧
      (∀ ξ, R < |ξ| → φ ξ = 0) ∧ (∫ v : ℝ, 𝓕 φ v) = 1 ∧
      Integrable (fun v : ℝ ↦ ‖v‖ * ‖𝓕 φ v‖) := by
  let b : ContDiffBump (0 : ℝ) := default
  have hbc : HasCompactSupport (fun ξ : ℝ ↦ (b ξ : ℂ)) :=
    b.hasCompactSupport.comp_left (by simp : ((0 : ℝ) : ℂ) = 0)
  let φ : SchwartzMap ℝ ℂ := hbc.toSchwartzMap (Complex.ofRealCLM.contDiff.comp b.contDiff)
  refine ⟨φ, b.rOut, φ.integrable, (𝓕 φ).integrable, ?_, ?_, ?_⟩
  · intro ξ hξ
    change (b ξ : ℂ) = 0
    rw [b.zero_of_le_dist (by simpa [Real.dist_eq] using hξ.le)]
    simp
  · have hi := φ.integrable.fourierInv_fourier_eq (𝓕 φ).integrable
      (v := 0) φ.continuous.continuousAt
    have hφ0 : φ 0 = 1 := by
      change (b 0 : ℂ) = 1
      rw [b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)]
      rfl
    rw [hφ0] at hi
    simpa [Real.fourierInv_eq] using hi
  · have hm := SchwartzMap.integrable_pow_mul volume (𝓕 φ : SchwartzMap ℝ ℂ) 1
    simpa only [pow_one] using! hm

/-- Band-limited smoothing determines a bounded Lipschitz function at infinity.
The finite first moment gives a uniform error `O(1/r)`; no Tauberian theorem is
hidden in the hypotheses. -/
theorem tendsto_zero_of_lipschitz_of_bandlimited
    {h : ℝ → ℂ} {C : ℝ} {L : ℝ≥0}
    (hL : LipschitzWith L h) (hb : ∀ t, ‖h t‖ ≤ C)
    (hsmooth : ∀ (φ : ℝ → ℂ) (R : ℝ), Integrable φ → Integrable (𝓕 φ) →
      (∀ ξ, R < |ξ| → φ ξ = 0) →
      Tendsto (fun T : ℝ ↦ ∫ t : ℝ, h t * 𝓕 φ (t - T)) atTop (𝓝 0)) :
    Tendsto h atTop (𝓝 0) := by
  obtain ⟨φ, R, hφ, hFφ, hsupp, hK1, hKm⟩ := exists_bandlimited_kernel
  let A : ℝ := (L : ℝ) * ∫ v : ℝ, ‖v‖ * ‖𝓕 φ v‖
  have hA : 0 ≤ A := mul_nonneg L.coe_nonneg (integral_nonneg fun v ↦ by positivity)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let r : ℝ := 1 + 2 * A / ε
  have hr : 0 < r := by dsimp [r]; positivity
  have herr : A / r < ε / 2 := by
    rw [div_lt_iff₀ hr]
    dsimp [r]
    field_simp
    nlinarith
  let φr : ℝ → ℂ := fun ξ ↦ φ (ξ / r)
  have hφr : Integrable φr := hφ.comp_div hr.ne'
  have hFφr : Integrable (𝓕 φr) := by
    change Integrable (fun t ↦ 𝓕 φr t)
    simp only [φr, fourier_comp_div _ hr.ne']
    exact (hFφ.comp_mul_left' hr.ne').smul |r|
  have hsupp_r : ∀ ξ, r * R < |ξ| → φr ξ = 0 := by
    intro ξ hξ
    apply hsupp
    rw [abs_div, abs_of_pos hr, lt_div_iff₀ hr]
    simpa only [mul_comm] using hξ
  have hlim := hsmooth φr (r * R) hφr hFφr hsupp_r
  filter_upwards [(Metric.tendsto_nhds.mp hlim) (ε / 2) (half_pos hε)] with T hT
  have heq : (∫ t : ℝ, h t * 𝓕 φr (t - T)) =
      ∫ v : ℝ, h (T + v / r) * 𝓕 φ v := by
    simp only [φr, fourier_comp_div _ hr.ne', abs_of_pos hr]
    exact scaled_pairing h (𝓕 φ) hr T
  have he := norm_scaled_average_sub_le hL hb hFφ hK1 hKm hr T
  rw [← heq] at he
  have he' : ‖(∫ t : ℝ, h t * 𝓕 φr (t - T)) - h T‖ < ε / 2 := by
    apply he.trans_lt
    calc
      (L : ℝ) / r * (∫ v : ℝ, ‖v‖ * ‖𝓕 φ v‖) = A / r := by dsimp [A]; ring
      _ < ε / 2 := herr
  rw [dist_zero_right] at hT ⊢
  rw [norm_sub_rev] at he'
  exact (norm_le_norm_add_norm_sub' _ _).trans_lt (add_lt_add hT he') |>.trans_eq (add_halves ε)


end Erdos241Research.FourierTauberian
