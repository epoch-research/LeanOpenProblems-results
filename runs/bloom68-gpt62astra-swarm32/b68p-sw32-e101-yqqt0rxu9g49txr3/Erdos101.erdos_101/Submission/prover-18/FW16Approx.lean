import Submission.FW16Defs

/-! # Smoothing a family of almost-everywhere directional-affine profiles
-/

namespace FW16

open Set Metric ContinuousLinearMap MeasureTheory Filter Function
open scoped ContDiff Topology Convolution

noncomputable section

def mollify (φ : ContDiffBump (0 : E)) (f : E → ℝ) : E → ℝ :=
  φ.normed volume ⋆[lsmul ℝ ℝ, volume] f

theorem mollify_apply (φ : ContDiffBump (0 : E)) (f : E → ℝ) (p : E) :
    mollify φ f p = ∫ z, φ.normed volume z * f (p - z) := rfl

theorem contDiff_mollify (φ : ContDiffBump (0 : E)) {f : E → ℝ}
    (hf : LocallyIntegrable f volume) : ContDiff ℝ ∞ (mollify φ f) :=
  φ.hasCompactSupport_normed.contDiff_convolution_left _ φ.contDiff_normed hf

private lemma mollify_integrable (φ : ContDiffBump (0 : E)) {f : E → ℝ}
    (hf : LocallyIntegrable f volume) (p : E) :
    Integrable (fun z => φ.normed volume z * f (p - z)) volume :=
  φ.hasCompactSupport_normed.convolutionExists_left (lsmul ℝ ℝ) φ.continuous_normed hf p

private lemma mollify_sub_mul (φ : ContDiffBump (0 : E)) {P Q : E → ℝ}
    (hP : LocallyIntegrable P volume) (hQ : LocallyIntegrable Q volume) (m : ℝ) :
    mollify φ (fun z => Q z - m * P z) = fun p => mollify φ Q p - m * mollify φ P p := by
  funext p
  simp only [mollify_apply]
  rw [← integral_const_mul, ← integral_sub (mollify_integrable φ hQ p)
    ((mollify_integrable φ hP p).const_mul m)]
  apply integral_congr_ae
  filter_upwards with z
  ring

private lemma smooth_direction {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (v : E) :
    ContDiff ℝ ∞ (D v f) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply (contDiff_const (c := v))

private lemma D_sub_mul {P Q : E → ℝ} (hP : Differentiable ℝ P) (hQ : Differentiable ℝ Q)
    (m : ℝ) (v : E) :
    D v (fun z => Q z - m * P z) = fun p => D v Q p - m * D v P p := by
  funext p
  simp [D, fderiv_fun_sub (hQ p) ((hP p).const_mul m), fderiv_const_mul (hP p), smul_eq_mul]

private lemma deriv_line {f : E → ℝ} (hf : Differentiable ℝ f) (p v : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ => f (p + s • v)) (D v f (p + t • v)) t := by
  apply (hf _).hasFDerivAt.comp_hasDerivAt t
  simpa using (((hasDerivAt_id' t).smul_const v).const_add p)

private lemma deriv_line_neg {f : E → ℝ} (hf : Differentiable ℝ f) (p v : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ => f (p + (-s) • v)) (-D v f (p + (-t) • v)) t := by
  simpa [Function.comp_def] using (deriv_line hf p v (-t)).comp t (hasDerivAt_neg t)

theorem directional_second_zero_of_centered {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (p v : E)
    (h : ∀ᶠ t : ℝ in 𝓝 0, f (p + t • v) + f (p + (-t) • v) = 2 * f p) :
    D v (D v f) p = 0 := by
  have hg := hf.differentiable (by simp)
  have hg' := (smooth_direction hf v).differentiable (by simp)
  have he : (fun t : ℝ => f (p + t • v) + f (p + (-t) • v)) =ᶠ[𝓝 0] fun _ => 2 * f p := h
  have hder : deriv (fun t : ℝ => f (p + t • v) + f (p + (-t) • v)) =
      fun t => D v f (p + t • v) - D v f (p + (-t) • v) := by
    funext t
    simpa only [sub_eq_add_neg] using ((deriv_line hg p v t).fun_add (deriv_line_neg hg p v t)).deriv
  have h₂ := he.deriv.deriv_eq
  rw [hder, ((deriv_line hg' p v 0).fun_sub (deriv_line_neg hg' p v 0)).deriv] at h₂
  simp at h₂
  linarith

private def profile (m : ℝ) (U V : ℝ → ℝ) (p : E) : ℝ :=
  p.1 * U (p.2 - m * p.1) + V (p.2 - m * p.1)

private lemma profile_centered (m : ℝ) (U V : ℝ → ℝ) (p : E) (t : ℝ) :
    profile m U V (p + t • dir m) + profile m U V (p + (-t) • dir m) = 2 * profile m U V p := by
  have slide (s : ℝ) : profile m U V (p + s • dir m) =
      (p.1 + s) * U (p.2 - m * p.1) + V (p.2 - m * p.1) := by
    dsimp [profile, dir]
    simp only [mul_one]
    rw [show p.2 + s * m - m * (p.1 + s) = p.2 - m * p.1 from by ring]
  rw [slide, slide]
  unfold profile
  ring

private lemma mollify_centered {Ω S : Set E} (hΩ : MeasurableSet Ω) (φ : ContDiffBump (0 : E))
    (hroom : ∀ x ∈ S, ball x φ.rOut ⊆ Ω) {f : E → ℝ} (hf : LocallyIntegrable f volume)
    {m : ℝ} {U V : ℝ → ℝ} (hprof : ∀ᵐ z ∂volume.restrict Ω, f z = profile m U V z)
    (p : E) (hp : p ∈ S) (t : ℝ) (hplus : p + t • dir m ∈ S) (hminus : p + (-t) • dir m ∈ S) :
    mollify φ f (p + t • dir m) + mollify φ f (p + (-t) • dir m) = 2 * mollify φ f p := by
  have hat (a : E) (ha : a ∈ S) : ∀ᵐ z ∂volume, φ.normed volume z ≠ 0 →
      f (a - z) = profile m U V (a - z) := by
    have ht := (volume.measurePreserving_sub_left a).quasiMeasurePreserving.ae
      ((ae_restrict_iff' hΩ).1 hprof)
    filter_upwards [ht] with z hz hn
    have hb : z ∈ ball (0 : E) φ.rOut := φ.support_normed_eq (μ := volume) ▸ hn
    apply hz (hroom a ha ?_)
    rw [mem_ball, dist_comm, dist_eq_norm_sub, sub_sub_cancel]
    simpa only [mem_ball, dist_zero_right] using hb
  simp only [mollify_apply]
  rw [← integral_add (mollify_integrable φ hf _) (mollify_integrable φ hf _), ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hat _ hplus, hat _ hminus, hat _ hp] with z h₁ h₂ h₀
  by_cases hz : φ.normed volume z = 0
  · simp [hz]
  · rw [h₁ hz, h₂ hz, h₀ hz]
    have hs (s : ℝ) : p + s • dir m - z = p - z + s • dir m := by abel
    rw [hs, hs, ← mul_add, profile_centered]
    ring

theorem mollify_directional_profile {Ω S : Set E} (hΩ : MeasurableSet Ω) (hS : IsOpen S)
    (φ : ContDiffBump (0 : E)) (hroom : ∀ x ∈ S, ball x φ.rOut ⊆ Ω) {f : E → ℝ}
    (hf : LocallyIntegrable f volume) {m : ℝ} {U V : ℝ → ℝ}
    (hprof : ∀ᵐ z ∂volume.restrict Ω, f z = z.1 * U (z.2 - m * z.1) + V (z.2 - m * z.1))
    (p : E) (hp : p ∈ S) : D (dir m) (D (dir m) (mollify φ f)) p = 0 := by
  apply directional_second_zero_of_centered (contDiff_mollify φ hf)
  have h₁ : Tendsto (fun t : ℝ => p + t • dir m) (𝓝 0) (𝓝 p) :=
    Continuous.tendsto' (by fun_prop) _ _ (by simp)
  have h₂ : Tendsto (fun t : ℝ => p + (-t) • dir m) (𝓝 0) (𝓝 p) :=
    Continuous.tendsto' (by fun_prop) _ _ (by simp)
  filter_upwards [h₁ (hS.mem_nhds hp), h₂ (hS.mem_nhds hp)] with t ht₁ ht₂
  exact mollify_centered hΩ φ hroom hf hprof p hp t ht₁ ht₂

theorem mollify_directional_pair {Ω S : Set E} (hΩ : MeasurableSet Ω) (hS : IsOpen S)
    (φ : ContDiffBump (0 : E)) (hroom : ∀ x ∈ S, ball x φ.rOut ⊆ Ω) {P Q : E → ℝ}
    (hP : LocallyIntegrable P volume) (hQ : LocallyIntegrable Q volume)
    {m : ℝ} {U V : ℝ → ℝ} (hprof : ∀ᵐ z ∂volume.restrict Ω,
      Q z - m * P z = z.1 * U (z.2 - m * z.1) + V (z.2 - m * z.1))
    (p : E) (hp : p ∈ S) :
    D (dir m) (D (dir m) (mollify φ Q)) p = m * D (dir m) (D (dir m) (mollify φ P)) p := by
  have hF : LocallyIntegrable (fun z => Q z - m * P z) volume := hQ.sub (hP.smul m)
  have h := mollify_directional_profile hΩ hS φ hroom hF hprof p hp
  have hP' := contDiff_mollify φ hP
  have hQ' := contDiff_mollify φ hQ
  rw [mollify_sub_mul φ hP hQ, D_sub_mul (hP'.differentiable (by simp))
    (hQ'.differentiable (by simp)), D_sub_mul ((smooth_direction hP' _).differentiable (by simp))
    ((smooth_direction hQ' _).differentiable (by simp))] at h
  exact sub_eq_zero.mp h

theorem approx_directional_profiles {ι : Type*} {Ω S : Set E} (hΩ : IsOpen Ω) (hS : IsOpen S)
    (hSc : IsCompact (closure S)) (hSΩ : closure S ⊆ Ω) {P Q : E → ℝ}
    (hP : LocallyIntegrable P volume) (hQ : LocallyIntegrable Q volume)
    {m : ι → ℝ} {U V : ι → ℝ → ℝ} (hprof : ∀ i, ∀ᵐ z ∂volume.restrict Ω,
      Q z - m i * P z = z.1 * U i (z.2 - m i * z.1) + V i (z.2 - m i * z.1)) :
    ∃ Pn Qn : ℕ → E → ℝ, (∀ n, ContDiff ℝ ∞ (Pn n)) ∧ (∀ n, ContDiff ℝ ∞ (Qn n)) ∧
      (∀ n p, p ∈ S → ∀ i, D (dir (m i)) (D (dir (m i)) (Qn n)) p =
        m i * D (dir (m i)) (D (dir (m i)) (Pn n)) p) ∧
      (∀ᵐ p ∂volume, Tendsto (fun n => Pn n p) atTop (𝓝 (P p)) ∧
        Tendsto (fun n => Qn n p) atTop (𝓝 (Q p))) := by
  obtain ⟨δ, hδ, hbuffer⟩ := hSc.exists_thickening_subset_open hΩ hSΩ
  let r (n : ℕ) : ℝ := δ / (n + 1 : ℝ)
  have hr (n : ℕ) : 0 < r n := by dsimp [r]; positivity
  let φ (n : ℕ) : ContDiffBump (0 : E) := ⟨r n / 2, r n, half_pos (hr n), half_lt_self (hr n)⟩
  have hroom (n : ℕ) (x : E) (hx : x ∈ S) : ball x (φ n).rOut ⊆ Ω := by
    have hrδ : (φ n).rOut ≤ δ := div_le_self hδ.le (by simp)
    exact (ball_subset_ball hrδ).trans ((ball_subset_thickening (subset_closure hx) δ).trans hbuffer)
  have ht : Tendsto (fun n => (φ n).rOut) atTop (𝓝 0) := by
    simpa [Function.comp_def, φ, r] using
      (tendsto_const_div_atTop_nhds_zero_nat δ).comp (tendsto_add_atTop_nat 1)
  have hb : ∀ᶠ n in atTop, (φ n).rOut ≤ 2 * (φ n).rIn :=
    .of_forall fun n => by dsimp [φ]; linarith
  refine ⟨fun n => mollify (φ n) P, fun n => mollify (φ n) Q,
    fun n => contDiff_mollify (φ n) hP, fun n => contDiff_mollify (φ n) hQ,
    fun n p hp i => mollify_directional_pair hΩ.measurableSet hS (φ n) (hroom n) hP hQ
      (hprof i) p hp, ?_⟩
  exact (ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable ht hb hP).and
    (ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable ht hb hQ)

theorem approx_directional_profiles_on {ι : Type*} {Ω S : Set E} (hΩ : IsOpen Ω) (hS : IsOpen S)
    (hSc : IsCompact (closure S)) (hSΩ : closure S ⊆ Ω) {P Q : E → ℝ}
    (hP : LocallyIntegrableOn P Ω volume) (hQ : LocallyIntegrableOn Q Ω volume)
    {m : ι → ℝ} {U V : ι → ℝ → ℝ} (hprof : ∀ i, ∀ᵐ z ∂volume.restrict Ω,
      Q z - m i * P z = z.1 * U i (z.2 - m i * z.1) + V i (z.2 - m i * z.1)) :
    ∃ Pn Qn : ℕ → E → ℝ, (∀ n, ContDiff ℝ ∞ (Pn n)) ∧ (∀ n, ContDiff ℝ ∞ (Qn n)) ∧
      (∀ n p, p ∈ S → ∀ i, D (dir (m i)) (D (dir (m i)) (Qn n)) p =
        m i * D (dir (m i)) (D (dir (m i)) (Pn n)) p) ∧
      (∀ᵐ p ∂volume.restrict S, Tendsto (fun n => Pn n p) atTop (𝓝 (P p)) ∧
        Tendsto (fun n => Qn n p) atTop (𝓝 (Q p))) := by
  obtain ⟨K, hK, hSK, hKΩ⟩ := exists_compact_between hSc hΩ hSΩ
  have hP' := ((hP.integrableOn_compact_subset hKΩ hK).integrable_indicator hK.measurableSet).locallyIntegrable
  have hQ' := ((hQ.integrableOn_compact_subset hKΩ hK).integrable_indicator hK.measurableSet).locallyIntegrable
  have hprof' (i : ι) : ∀ᵐ z ∂volume.restrict (interior K),
      K.indicator Q z - m i * K.indicator P z = z.1 * U i (z.2 - m i * z.1) +
        V i (z.2 - m i * z.1) := by
    filter_upwards [ae_restrict_mem isOpen_interior.measurableSet,
      ae_restrict_of_ae_restrict_of_subset (interior_subset.trans hKΩ) (hprof i)] with z hz h
    simpa only [indicator_of_mem (interior_subset hz)] using h
  obtain ⟨Pn, Qn, hnP, hnQ, hpde, hc⟩ :=
    approx_directional_profiles isOpen_interior hS hSc hSK hP' hQ' hprof'
  refine ⟨Pn, Qn, hnP, hnQ, hpde, ?_⟩
  filter_upwards [ae_restrict_mem hS.measurableSet, ae_restrict_of_ae hc] with p hp h
  simpa only [indicator_of_mem (interior_subset (hSK (subset_closure hp)))] using h


end

end FW16
