import Submission.Contrast
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Localizing a measure with Fourier decay

A restriction of a measure need not inherit its pointwise Fourier decay.
We use positive polynomial tilts in a single cosine, which do inherit it,
with no requirement that the implied constants be uniform over the tilts.
-/

noncomputable section
namespace Erdos972.Spectral
open MeasureTheory Filter Erdos972.Analytic Polynomial
open scoped Topology

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {f g : ℝ → ℝ} {D u : ℝ}

private def Weighted (μ : Measure ℝ) (f : ℝ → ℝ) :=
  ∀ u : ℝ, ∃ D : ℝ, 0 ≤ D ∧ ∀ t ≥ (2:ℝ),
    ‖∫ x, f x • osc ((t+u)*x) ∂μ‖ * (Real.log t)^2 ≤ D

private lemma shift_transform (_hD : 0 ≤ D) (h : ∀ t ≥ 2, ‖transform μ t‖ ≤ D/(Real.log t)^2)
    (u : ℝ) : ∃ E : ℝ, 0 ≤ E ∧ ∀ t ≥ (2:ℝ), ‖transform μ (t+u)‖ * (Real.log t)^2 ≤ E := by
  let M := 4+2*|u|
  refine ⟨max (4*D) (M^2),by positivity,fun t ht => ?_⟩
  have h₀ : 0 ≤ Real.log t := Real.log_nonneg (by linarith)
  by_cases ht' : M ≤ t
  · have hu := neg_le_abs u
    have h₁ : 2 ≤ t+u := by unfold M at ht'; linarith
    have h₂ : t ≤ (t+u)^2 := by unfold M at ht'; nlinarith
    have h₃ := Real.log_le_log (by linarith) h₂
    rw [Real.log_pow, Nat.cast_ofNat] at h₃
    have h₄ := (le_div_iff₀ (sq_pos_of_pos (Real.log_pos (by linarith)))).mp (h _ h₁)
    refine le_trans ?_ (le_max_left ..)
    linarith only [h₄,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₀ h₃ 2)
      (norm_nonneg (transform μ (t+u)))]
  have h₁ : ‖transform μ (t+u)‖ ≤ 1 := by
    unfold transform
    refine (norm_integral_le_of_norm_le_const (C := 1) ?_).trans (by simp)
    filter_upwards with x using (norm_osc _).le
  refine le_trans ?_ (le_max_right ..)
  exact (mul_le_of_le_one_left (sq_nonneg _) h₁).trans (pow_le_pow_left₀ h₀
    ((Real.log_le_self (by linarith)).trans (not_le.mp ht').le) _)

omit [IsProbabilityMeasure μ] in
private lemma osc_int (hi : Integrable f μ) (t : ℝ) :
    Integrable (fun x => f x • osc (t*x)) μ := by
  refine Integrable.mono' hi.norm (hi.aestronglyMeasurable.smul
    (Continuous.aestronglyMeasurable (by fun_prop))) ?_
  filter_upwards with x
  rw [norm_smul, norm_osc,mul_one]

omit [IsProbabilityMeasure μ] in
private lemma Weighted.add (hf : Weighted μ f) (hg : Weighted μ g) (hi : Integrable f μ)
    (hj : Integrable g μ) : Weighted μ (fun x => f x + g x) := by
  intro u
  obtain ⟨A,hA,h⟩ := hf u
  obtain ⟨B,hB,k⟩ := hg u
  refine ⟨A+B,by positivity,fun t ht => ?_⟩
  simp_rw [add_smul]
  rw [integral_add (osc_int hi _) (osc_int hj _)]
  refine (mul_le_mul_of_nonneg_right (norm_add_le ..) (sq_nonneg _)).trans ?_
  rw [add_mul]
  exact add_le_add (h _ ht) (k _ ht)

private lemma cos_shift (b x u t c : ℝ) :
    (c * Real.cos (b*x)) • osc ((t+u)*x) =
    (1/2:ℝ) • (c • osc ((t+(u+b))*x) + c • osc ((t+(u-b))*x)) := by
  rw [show (t+(u+b))*x = (t+u)*x + b*x by ring,
    show (t+(u-b))*x = (t+u)*x + -(b*x) by ring,osc_add,osc_add]
  simp only [Complex.real_smul,Complex.ofReal_mul c, Complex.ofReal_cos,Complex.cos,osc,
    Complex.ofReal_neg,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat, neg_mul]
  ring

omit [IsProbabilityMeasure μ] in
private lemma Weighted.cos (hf : Weighted μ f) (hi : Integrable f μ) (b : ℝ) :
    Weighted μ (fun x => f x * Real.cos (b*x)) := by
  intro u
  obtain ⟨A,hA,h⟩ := hf (u+b)
  obtain ⟨B,hB,k⟩ := hf (u-b)
  refine ⟨(1/2)*(A+B),by positivity,fun t ht => ?_⟩
  simp_rw [cos_shift]
  rw [integral_smul,integral_add (osc_int hi _) (osc_int hi _),norm_smul,
    Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2),mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  refine (mul_le_mul_of_nonneg_right (norm_add_le ..) (sq_nonneg _)).trans ?_
  rw [add_mul]
  exact add_le_add (h _ ht) (k _ ht)

lemma poly_int (p : ℝ[X]) (b : ℝ) :
    Integrable (fun x => p.eval (Real.cos (b*x))) μ := by
  have ht : Continuous (fun x : ℝ => ‖p.eval x‖) := p.continuous.norm
  obtain ⟨M,hM⟩ := isCompact_Icc.bddAbove_image (K := Set.Icc (-1:ℝ) 1) ht.continuousOn
  refine Integrable.of_bound (Continuous.aestronglyMeasurable (p.continuous.comp
    (by fun_prop : Continuous (fun x => Real.cos (b*x))))) M ?_
  filter_upwards with x
  exact hM (Set.mem_image_of_mem _ (Real.cos_mem_Icc _))

private lemma poly_weight (hD : 0 ≤ D) (h : ∀ t ≥ 2, ‖transform μ t‖ ≤ D/(Real.log t)^2)
    (p : ℝ[X]) (b : ℝ) : Weighted μ (fun x => p.eval (Real.cos (b*x))) := by
  induction p using Polynomial.induction_on with
  | C a =>
    intro u
    obtain ⟨E,hE,he⟩ := shift_transform hD h u
    refine ⟨‖a‖*E,by positivity,fun t ht => ?_⟩
    simp only [eval_C,integral_smul,norm_smul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (he t ht) (norm_nonneg _)
  | add p q hp hq =>
    simp only [eval_add]
    exact hp.add hq (poly_int p b) (poly_int q b)
  | monomial n a ih =>
    rw [pow_succ,← mul_assoc]
    simpa only [eval_mul,eval_X] using ih.cos (poly_int _ b) b

private def tilted (μ : Measure ℝ) (f : ℝ → ℝ) :=
  μ.withDensity (fun x => ENNReal.ofReal (f x))

omit [IsProbabilityMeasure μ] in
private lemma tilt_val (hi : Integrable f μ) (hn : ∀ x, 0 ≤ f x) {s : Set ℝ}
    (hs : MeasurableSet s) :
    tilted μ f s = ENNReal.ofReal (∫ x in s, f x ∂μ) := by
  rw [tilted,withDensity_apply _ hs,ofReal_integral_eq_lintegral_ofReal hi.integrableOn
    (Eventually.of_forall hn)]

omit [IsProbabilityMeasure μ] in
private lemma tilt_log (h : Weighted μ f) (hn : ∀ x, 0 ≤ f x) (hm : Measurable f) :
    Decays (tilted μ f) := by
  obtain ⟨D,hD,h⟩ := h 0
  refine decays_of_log hD (fun t ht => ?_)
  rw [transform, tilted, integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal
    (by filter_upwards with x using ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (hn _)]
  rw [le_div_iff₀ (sq_pos_of_pos (Real.log_pos (by linarith)))]
  simpa only [add_zero] using h t ht

/-- A uniform positive proportion also holds for all strictly positive polynomial
weights in a cosine. -/
theorem weighted_success {a C : ℝ} (ha : 0 < a) (haC : a ≤ C)
    (hc : ∀ᵐ x ∂μ, x ∈ Set.Icc a C)
    (hD : 0 ≤ D) (h : ∀ t ≥ 2, ‖transform μ t‖ ≤ D/(Real.log t)^2) :
    ∃ r : ℝ, 0 < r ∧ ∀ (N : ℕ) (p : ℝ[X]) (b : ℝ),
      (∀ x, 0 < p.eval (Real.cos (b*x))) →
      r * (∫ x, p.eval (Real.cos (b*x)) ∂μ) ≤
        ∫ x in {x | bad N x}ᶜ, p.eval (Real.cos (b*x)) ∂μ := by
  obtain ⟨r,hr,hs⟩ := uniform_success ha haC
  refine ⟨r,hr,fun N p b hp => ?_⟩
  let f (x : ℝ) := p.eval (Real.cos (b*x))
  let m := ∫ x, f x ∂μ
  have hi : Integrable f μ := poly_int ..
  have hf : 0 < m := by
    have h₀ : 0 ≤ᵐ[μ] f := Eventually.of_forall fun x => (hp x).le
    refine lt_of_le_of_ne (integral_nonneg_of_ae h₀) ?_
    intro he
    obtain ⟨x,hx⟩ := ((integral_eq_zero_iff_of_nonneg_ae h₀ hi).mp he.symm).exists
    exact (hp x).ne' hx
  let g (x : ℝ) := f x / m
  have hgn : ∀ x, 0 ≤ g x := fun x => div_nonneg (hp x).le hf.le
  have hgi : Integrable g μ := hi.div_const m
  have hg : Measurable g := (p.continuous.comp (by fun_prop :
    Continuous (fun x => Real.cos (b*x)))).measurable.div_const m
  have ht : Weighted μ g := by
    simpa only [g,f,div_eq_inv_mul,eval_mul,eval_C] using
      poly_weight hD h (Polynomial.C m⁻¹ * p) b
  have hμ : IsProbabilityMeasure (tilted μ g) := by
    constructor
    rw [tilt_val hgi hgn MeasurableSet.univ,setIntegral_univ]
    unfold g
    rw [integral_div,show (∫ x, f x ∂μ) = m from rfl,div_self hf.ne',ENNReal.ofReal_one]
  have hν : ∀ᵐ x ∂tilted μ g, x ∈ Set.Icc a C :=
    hc.filter_mono (withDensity_absolutelyContinuous μ _).ae_le
  have hr' := hs _ hν (tilt_log ht hgn hg) N
  rw [measureReal_def,tilt_val hgi hgn (bad_meas N).compl,
    ENNReal.toReal_ofReal (integral_nonneg hgn)] at hr'
  unfold g at hr'
  rw [integral_div] at hr'
  exact (le_div_iff₀ hf).mp hr'

end Erdos972.Spectral
