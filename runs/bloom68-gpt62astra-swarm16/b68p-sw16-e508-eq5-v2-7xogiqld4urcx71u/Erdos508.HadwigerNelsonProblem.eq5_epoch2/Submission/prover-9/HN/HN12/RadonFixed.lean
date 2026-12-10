import Submission.HN.HN12.RadonL1

/-! # Thin circular averages of a fixed integrable function converge to its line averages

We use unnormalized angles, and the input is not evaluated at any chosen representative
of an `Lp` class. All restrictions to individual curves before applying Fubini are for
*continuous* test inputs; the final density step uses plane `L¹` approximation.
-/

noncomputable section
namespace HNFixedRadon
open Set Filter MeasureTheory Real Function
open scoped Topology

private lemma cis_norm (t : ℝ) : ‖cis t‖ = 1 := Complex.norm_exp_ofReal_mul_I t
private lemma cis_add (a b : ℝ) : cis (a+b) = cis a * cis b := by
  simp [cis, add_mul, Complex.exp_add]
private lemma cis_periodic : Periodic cis (2*π) := by
  intro t
  simpa [cis, Complex.ofReal_add, Complex.ofReal_mul] using Complex.exp_mul_I_periodic (t:ℂ)

/-- A shifted full turn is interchangeable even for an unregularized scalar test. -/
private lemma integral_shift (g : ℂ → ℝ) (θ : ℝ) :
    (∫ a in angleSet, g (cis a)) = ∫ a in angleSet, g (cis (θ+a)) := by
  let F := fun a => g (cis a)
  have hper : Periodic F (2*π) := fun a => congrArg g (cis_periodic a)
  have h := hper.intervalIntegral_add_eq (-π) (θ-π)
  rw [show -π + 2 * π = π by ring, show θ - π + 2 * π = θ + π by ring,
    show θ - π = θ + -π by ring] at h
  change (∫ a in Ioc (-π) π, F a) = ∫ a in Ioc (-π) π, F (θ+a)
  rw [← intervalIntegral.integral_of_le (show -π ≤ π by linarith [pi_pos]),
    ← intervalIntegral.integral_of_le (show -π ≤ π by linarith [pi_pos]),
    intervalIntegral.integral_comp_add_left]
  exact h

/-- Input sampled using `a = θ + ε*s` in a thin circle. -/
private def scaledPoint (ε : ℝ) (p : ℝ × ℝ) (s : ℝ) : ℂ :=
  cis p.1 * (p.2 - (cis (ε*s) - 1) / (ε:ℂ))

private lemma curved_eq_scaled (f : ℂ → ℝ) {ε : ℝ} (he : 0 < ε) (p : ℝ × ℝ) :
    curved ε f p = ∫ s in Ioc (-(π/ε)) (π/ε), f (scaledPoint ε p s) := by
  let g := fun w : ℂ => f (((((1+ε*p.2:ℝ):ℂ) * cis p.1) - w) / (ε:ℂ))
  change ε⁻¹ * (∫ a in angleSet, g (cis a)) = _
  rw [integral_shift g p.1]
  let F := fun a => g (cis (p.1+a))
  change ε⁻¹ * (∫ a in Ioc (-π) π, F a) = _
  have hp : 0 ≤ π/ε := by positivity
  have he' := intervalIntegral.integral_comp_mul_left (a:= -(π/ε)) (b:=π/ε) F he.ne'
  rw [show ε * -(π / ε) = -π by field_simp, show ε*(π/ε) = π by field_simp,
    intervalIntegral.integral_of_le (show -(π/ε) ≤ π/ε by linarith),
    intervalIntegral.integral_of_le (show -π ≤ π by linarith [pi_pos]), smul_eq_mul] at he'
  rw [← he']
  apply integral_congr_ae; apply ae_of_all; intro s
  dsimp only [F, g, scaledPoint]
  congr 1
  rw [cis_add]
  push_cast
  have hec : (ε:ℂ) ≠ 0 := by exact_mod_cast he.ne'
  field_simp [hec]; ring

private lemma scaledPoint_lim (p : ℝ × ℝ) (s : ℝ) :
    Tendsto (fun ε => scaledPoint ε p s) (𝓝[>] 0) (𝓝 (flatSample (p,s))) := by
  have hfun : HasDerivAt (fun a : ℝ => cis (a*s)) ((s:ℂ)*Complex.I) 0 := by
    simpa [cis] using (((((hasDerivAt_id (0:ℝ)).mul_const s).ofReal_comp).mul_const Complex.I).cexp)
  have hq := hfun.tendsto_slope_zero_right
  have hq' : Tendsto (fun ε : ℝ => (cis (ε*s) - 1) / (ε:ℂ)) (𝓝[>] 0) (𝓝 ((s:ℂ)*Complex.I)) := by
    simpa only [zero_add, zero_mul, cis, Complex.ofReal_zero, Complex.exp_zero, Complex.real_smul,
      Complex.ofReal_inv, div_eq_inv_mul] using hq
  simpa only [scaledPoint, flatSample, mul_comm (s:ℂ) Complex.I] using
    (tendsto_const_nhds (x:=cis p.1)).mul ((tendsto_const_nhds (x:=(p.2:ℂ))).sub hq')

private lemma chord_lower {a : ℝ} (ha : |a| ≤ π) : (2/π)*|a| ≤ ‖cis a-1‖ := by
  rw [cis, mul_comm (a:ℂ) Complex.I, Complex.norm_exp_I_mul_ofReal_sub_one,
    Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have hx : |a/2| ≤ π/2 := by simpa only [abs_div, abs_of_pos (by norm_num : (0:ℝ)<2)] using
    (div_le_div_of_nonneg_right ha (by norm_num : (0:ℝ) ≤ 2))
  have h := Real.mul_abs_le_abs_sin hx
  rw [abs_div, abs_of_pos (by norm_num : (0:ℝ)<2)] at h
  linarith

/-- A bounded root-plane sample on a single turn has a uniformly bounded stretched angle. -/
private lemma abs_s_le {ε S T : ℝ} (he : 0 < ε) {p : ℝ × ℝ} (hr : |p.2| ≤ T)
    {s : ℝ} (hs : s ∈ Ioc (-(π/ε)) (π/ε)) (h : ‖scaledPoint ε p s‖ ≤ S) :
    |s| ≤ (π/2)*(S+T) := by
  have hq : ‖(cis (ε*s) - 1) / (ε:ℂ)‖ ≤ S + T := by
    calc _ = ‖(p.2:ℂ) - (p.2 - (cis (ε*s)-1)/(ε:ℂ))‖ := by rw [sub_sub_cancel]
         _ ≤ ‖(p.2:ℂ)‖ + ‖(p.2:ℂ) - (cis (ε*s)-1)/(ε:ℂ)‖ := norm_sub_le ..
         _ ≤ T + S := by simpa [scaledPoint, norm_mul, cis_norm] using add_le_add hr h
         _ = S + T := add_comm ..
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos he] at hq
  have ba : |ε*s| ≤ π := abs_le.mpr ⟨by
    have hsl := (neg_lt.mp hs.1); have := (lt_div_iff₀ he).mp hsl; linarith [mul_comm ε s], by
    have := (le_div_iff₀ he).mp hs.2; linarith [mul_comm ε s]⟩
  have hlow := chord_lower ba
  rw [abs_mul, abs_of_pos he] at hlow
  have h' := hlow.trans ((div_le_iff₀ he).mp hq)
  have := (mul_le_mul_iff_right₀ he).mp (show ε * ((2/π) * |s|) ≤ ε * (S+T) by nlinarith only [h'])
  field_simp at this
  linarith

/-- Both sampling integrals can be cut off at the same fixed stretched angle. -/
private lemma common_cutoff {f : ℂ → ℝ} (hc : HasCompactSupport f) (R : ℝ) :
    ∃ K : ℝ, 0 < K ∧
      (∀ p : ℝ × ℝ, flat f p = ∫ s in Ioc (-K) K, f (flatSample (p,s))) ∧
      ∀ᶠ ε in 𝓝[>] 0, ∀ p : ℝ × ℝ, |p.2| ≤ R →
        curved ε f p = ∫ s in Ioc (-K) K, f (scaledPoint ε p s) := by
  obtain ⟨S, hS, hs⟩ := hc.isCompact.isBounded.subset_closedBall_lt 0 0
  have hsize (z : ℂ) (hz : f z ≠ 0) : ‖z‖ ≤ S := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hs (subset_tsupport f hz)
  let K := 1 + max S ((π/2)*(S+R))
  have hSK : S < K := by dsimp [K]; linarith [le_max_left S ((π/2)*(S+R))]
  have hTK : (π/2)*(S+R) < K := by dsimp [K]; linarith [le_max_right S ((π/2)*(S+R))]
  have hK : 0 < K := hS.trans hSK
  refine ⟨K,hK,?_,?_⟩
  · intro p
    apply Eq.symm; apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro s hnot
    by_contra hf
    have hh := hsize _ hf
    simp only [flatSample, norm_mul, cis_norm, one_mul] at hh
    have hs' : |s| ≤ S := by
      apply le_trans _ hh
      simpa using Complex.abs_im_le_norm ((p.2:ℂ) - Complex.I*(s:ℂ))
    exact hnot ⟨(abs_lt.mp (hs'.trans_lt hSK)).1, (abs_lt.mp (hs'.trans_lt hSK)).2.le⟩
  · filter_upwards [Ioo_mem_nhdsGT (div_pos pi_pos hK)] with ε he
    have hep := he.1
    have hKK : K < π/ε := (lt_div_iff₀ hep).mpr (by simpa only [mul_comm] using (lt_div_iff₀ hK).mp he.2)
    intro p hpr
    rw [curved_eq_scaled f hep]
    rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
    apply integral_congr_ae; apply ae_of_all; intro s
    by_cases hsmall : s ∈ Ioc (-K) K
    · have hbig : s ∈ Ioc (-(π/ε)) (π/ε) := ⟨lt_trans (neg_lt_neg hKK) hsmall.1, hsmall.2.trans hKK.le⟩
      simp [hbig, hsmall]
    · by_cases hbig : s ∈ Ioc (-(π/ε)) (π/ε)
      · have heq : f (scaledPoint ε p s) = 0 := by
          by_contra hne
          have hx := (abs_s_le hep hpr hbig (hsize _ hne)).trans_lt hTK
          exact hsmall ⟨(abs_lt.mp hx).1,(abs_lt.mp hx).2.le⟩
        simp [hbig, hsmall, heq]
      · simp [hbig,hsmall]

private lemma ae_in_cylinder (R : ℝ) : ∀ᵐ p ∂cylinder R, |p.2| ≤ R := by
  have h : ∀ᵐ p : ℝ × ℝ ∂cylinder R, p.2 ∈ Icc (-R) R :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Icc)
  filter_upwards [h] with p hp using abs_le.mpr hp

/-- The compactly supported continuous core: strict pointwise convergence on each radial
line and a uniform bound obtained from the finite stretched-angle cutoff. -/
theorem tendsto_integral_abs_curved_sub_flat_cc (R : ℝ) (f : ℂ → ℝ) (hf : Continuous f)
    (hc : HasCompactSupport f) :
    Tendsto (fun ε => ∫ p, |curved ε f p - flat f p| ∂cylinder R) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨K,_,hflat,hcurved⟩ := common_cutoff hc R
  obtain ⟨C,hC⟩ := hf.bounded_above_of_compact_support hc
  let μ := (volume : Measure ℝ).restrict (Ioc (-K) K)
  have : IsFiniteMeasure μ := by dsimp [μ]; infer_instance
  let M := C * μ.real univ
  have hbound (G : ℝ → ℂ) : ‖∫ s, f (G s) ∂μ‖ ≤ M :=
    norm_integral_le_of_norm_le_const (ae_of_all _ fun s => hC _)
  have hconv (p : ℝ × ℝ) (hp : |p.2| ≤ R) : Tendsto (fun ε => curved ε f p) (𝓝[>] 0) (𝓝 (flat f p)) := by
    have H : Tendsto (fun ε => ∫ s, f (scaledPoint ε p s) ∂μ) (𝓝[>] 0)
        (𝓝 (∫ s, f (flatSample (p,s)) ∂μ)) := by
      apply tendsto_integral_filter_of_dominated_convergence (fun _ => C)
      · apply Eventually.of_forall; intro ε
        exact (hf.comp (show Continuous (scaledPoint ε p) by unfold scaledPoint cis; fun_prop)).aestronglyMeasurable
      · exact Eventually.of_forall fun _ => ae_of_all _ fun _ => hC _
      · exact integrable_const _
      · exact ae_of_all _ fun s => (hf.tendsto _).comp (scaledPoint_lim p s)
    rw [hflat p]
    exact H.congr' (hcurved.mono fun ε hε => (hε p hp).symm)
  have H : Tendsto (fun ε => ∫ p, |curved ε f p - flat f p| ∂cylinder R) (𝓝[>] 0)
      (𝓝 (∫ _ : ℝ × ℝ, (0:ℝ) ∂cylinder R)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => M+M)
    · exact Eventually.of_forall fun ε => ((measurable_curved ε hf.measurable).sub
        (measurable_flat hf.measurable)).abs.aestronglyMeasurable
    · filter_upwards [hcurved] with ε he
      filter_upwards [ae_in_cylinder R] with p hp
      rw [Real.norm_eq_abs, abs_abs, ← Real.norm_eq_abs, he p hp, hflat p]
      exact (norm_sub_le ..).trans (add_le_add (hbound _) (hbound _))
    · exact integrable_const _
    · filter_upwards [ae_in_cylinder R] with p hp
      simpa only [sub_self, abs_zero] using ((hconv p hp).sub_const (flat f p)).abs
  simpa using H

/-- Uniformly thin, full-circle arclength averages tend in cylinder `L¹` to the flat
Radon transform of any fixed (not necessarily continuous) integrable input. -/
theorem tendsto_integral_abs_curved_sub_flat (R : ℝ) {f : ℂ → ℝ} (hf : Integrable f) :
    Tendsto (fun ε => ∫ p, |curved ε f p - flat f p| ∂cylinder R) (𝓝[>] 0) (𝓝 0) :=
  tendsto_integral_abs_curved_sub_flat_of_compact R (tendsto_integral_abs_curved_sub_flat_cc R) hf

/-- Line averages are invariant under reversal of the chosen transverse coordinate. -/
theorem flat_eq_pos (f : ℂ → ℝ) (p : ℝ × ℝ) :
    flat f p = ∫ s : ℝ, f (cis p.1 * ((p.2:ℂ) + Complex.I * (s:ℂ))) := by
  rw [← integral_neg_eq_self (fun s : ℝ => f (cis p.1 * ((p.2:ℂ) + Complex.I * (s:ℂ))))]
  simp only [flat, Complex.ofReal_neg, mul_neg, ← sub_eq_add_neg]

end HNFixedRadon
