import Mathlib

/-!
The angle parameter for the circle, and absolute continuity for the sum of two
independent directions. Only the null sets of the angular measure matter, so
we use Lebesgue measure on the whole real line.
-/

open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal Real

noncomputable section
namespace HN.Regular

def dir (t : ℝ) : ℂ := ⟨Real.cos t, Real.sin t⟩

lemma dir_continuous : Continuous dir :=
  Complex.equivRealProdCLM.symm.continuous.comp
    (Real.continuous_cos.prodMk Real.continuous_sin)

lemma dir_norm (t : ℝ) : ‖dir t‖ = 1 := by
  have h : ‖dir t‖ ^ 2 = 1 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simpa only [dir, sq] using Real.cos_sq_add_sin_sq t
  nlinarith [norm_nonneg (dir t)]

lemma dir_arg {z : ℂ} (hz : ‖z‖ = 1) : dir z.arg = z := by
  have hn : z ≠ 0 := norm_ne_zero_iff.mp (by simp [hz])
  apply Complex.ext
  · change Real.cos z.arg = _
    rw [Complex.cos_arg hn, hz, div_one]
  · change Real.sin z.arg = _
    rw [Complex.sin_arg, hz, div_one]

lemma dir_antipodal (t : ℝ) : dir (t + π) = -dir t := by
  apply Complex.ext <;> simp [dir, Real.cos_add_pi, Real.sin_add_pi]

/- Around any point with nonsingular strict derivative, a null set pulls
back to a null set. The support of the restricted measure lets us use this
local fact at just one point if the preimage had positive measure. -/
private lemma ae_pullback {f : ℝ × ℝ → ℝ × ℝ}
    (hf : ∀ᵐ p ∂volume, ∃ D : ℝ × ℝ →L[ℝ] ℝ × ℝ, HasStrictFDerivAt f D p ∧ D.det ≠ 0)
    {P : ℝ × ℝ → Prop} (hP : ∀ᵐ q ∂volume, P q) : ∀ᵐ p ∂volume, P (f p) := by
  let S := {p | ¬ P (f p)}
  have hs : ∀ᵐ p ∂volume, p ∈ S → p ∈ (volume.restrict S).support :=
    (ae_restrict_iff Measure.isClosed_support.measurableSet).mp Measure.support_mem_ae
  filter_upwards [hs, hf] with p hp hd
  by_contra hn
  obtain ⟨D, hD, hD'⟩ := hd
  have hpos : 0 < (|D.det|).toNNReal := Real.toNNReal_pos.mpr (abs_pos.mpr hD')
  obtain ⟨m, hm, hm'⟩ := exists_between hpos
  have hlt : (m : ℝ≥0∞) < ENNReal.ofReal |D.det| := ENNReal.coe_lt_coe.mpr hm'
  obtain ⟨δ, hδ, hδpos⟩ :=
    ((mul_le_addHaar_image_of_lt_det volume D hlt).and self_mem_nhdsWithin).exists
  obtain ⟨U, hu, hU⟩ := hD.approximates_deriv_on_nhds (Or.inr hδpos)
  obtain ⟨V, hVU, hV, hpV⟩ := mem_nhds_iff.mp hu
  have hVS := (Measure.mem_support_iff_forall p).mp (hp hn) V (hV.mem_nhds hpV)
  rw [Measure.restrict_apply hV.measurableSet] at hVS
  have hle := hδ (V ∩ S) f (hU.mono_set (inter_subset_left.trans hVU))
  have him : 0 < volume (f '' (V ∩ S)) :=
    lt_of_lt_of_le (ENNReal.mul_pos (ENNReal.coe_pos.mpr hm).ne' hVS.ne') hle
  have hzero : volume (f '' (V ∩ S)) = 0 := by
    apply measure_mono_null _ (ae_iff.mp hP)
    rintro _ ⟨q, hq, rfl⟩
    exact hq.2
  exact him.ne' hzero

private def sums (p : ℝ × ℝ) : ℝ × ℝ :=
  (Real.cos p.1 + Real.cos p.2, Real.sin p.1 + Real.sin p.2)

private lemma sums_derivative (p : ℝ × ℝ) (h : Real.sin (p.1 - p.2) ≠ 0) :
    ∃ D : ℝ × ℝ →L[ℝ] ℝ × ℝ, HasStrictFDerivAt sums D p ∧ D.det ≠ 0 := by
  have h₁ := hasStrictFDerivAt_fst (𝕜 := ℝ) (p := p)
  have h₂ := hasStrictFDerivAt_snd (𝕜 := ℝ) (p := p)
  refine ⟨_, (h₁.cos.add h₂.cos).prodMk (h₁.sin.add h₂.sin), ?_⟩
  intro hd
  apply LinearMap.det_eq_zero_iff_ker_ne_bot.mp hd
  apply LinearMap.ker_eq_bot'.mpr
  rintro ⟨a, b⟩ hab
  have h₃ : -Real.sin p.1 * a + -Real.sin p.2 * b = 0 := congrArg Prod.fst hab
  have h₄ : Real.cos p.1 * a + Real.cos p.2 * b = 0 := congrArg Prod.snd hab
  rw [Real.sin_sub] at h
  refine Prod.ext (mul_eq_zero.mp ?_ |>.resolve_left h) (mul_eq_zero.mp ?_ |>.resolve_left h)
  · change (Real.sin p.1 * Real.cos p.2 - Real.cos p.1 * Real.sin p.2) * a = 0
    linear_combination -Real.cos p.2 * h₃ - Real.sin p.2 * h₄
  · change (Real.sin p.1 * Real.cos p.2 - Real.cos p.1 * Real.sin p.2) * b = 0
    linear_combination Real.cos p.1 * h₃ + Real.sin p.1 * h₄

private lemma ae_nonparallel :
    ∀ᵐ p : ℝ × ℝ ∂volume, Real.sin (p.1 - p.2) ≠ 0 := by
  rw [Measure.volume_eq_prod, Measure.ae_prod_iff_ae_ae]
  · apply ae_of_all
    intro t
    have h := (countable_range (fun n : ℤ ↦ t - n * π)).measure_zero volume
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp h] with s hs
    intro hz
    obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp hz
    exact hs ⟨n, by dsimp at hn ⊢; linarith⟩
  · exact (isOpen_ne_fun (Real.continuous_sin.comp (continuous_fst.sub continuous_snd)) continuous_const).measurableSet

/-- A planar conull condition holds after two steps, even from a fixed initial point. -/
lemma ae_two_steps {P : ℂ → Prop} (hP : ∀ᵐ z ∂volume, P z) :
    ∀ᵐ t ∂volume, ∀ᵐ s ∂volume, P (dir t + dir s) := by
  have h := (MeasurePreserving.symm _
    Complex.volume_preserving_equiv_real_prod).quasiMeasurePreserving.ae hP
  have h' := ae_pullback (f := sums)
    (ae_nonparallel.mono fun p hp ↦ sums_derivative p hp) h
  rw [Measure.volume_eq_prod] at h'
  exact Measure.ae_ae_of_ae_prod h'

end HN.Regular
