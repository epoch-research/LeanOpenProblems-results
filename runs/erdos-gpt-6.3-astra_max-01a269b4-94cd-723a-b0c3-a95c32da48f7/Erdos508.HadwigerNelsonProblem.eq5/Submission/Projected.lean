import Submission.ModeLimit
import Submission.Rigidity

/-!
# Projecting the unit-distance equation

By radial rigidity the removed part contributes zero, so unit-distance
orthogonality is preserved by the projection onto the continuous part.
-/

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace
noncomputable section
namespace HN.Harm

variable {μ : Measure X} [IsFiniteMeasure μ]

omit [IsFiniteMeasure μ] in
lemma Radial.integral_unit (hr : Radial μ) {u : A} (hu : ‖u‖ = 1) :
    (∫ χ, ev u χ ∂μ) = ∫ χ, ev 1 χ ∂μ := by
  conv_rhs => rw [← (hr u hu).map_eq]
  rw [integral_map (hr u hu).measurable.aemeasurable (continuous_ev 1).aestronglyMeasurable]
  simp only [ev_act,mul_one]

private lemma inner_projected {v : H μ} (hi : ∀ᵐ χ ∂μ, v χ = 0 ∨ v χ = 1) (z w : A) :
    ⟪modulate z v,modulate w v⟫ = (∫ χ in {χ | v χ = 0}ᶜ, ev (w-z) χ ∂μ).re := by
  let S := {χ | v χ = 0}
  have hm : MeasurableSet S := measurableSet_eq_fun (Lp.stronglyMeasurable v).measurable
    measurable_const
  change _ = RCLike.re (∫ χ in Sᶜ, ev (w-z) χ ∂μ)
  rw [L2.inner_def,← integral_re (integrable_ev _ _),← integral_indicator hm.compl]
  refine integral_congr_ae ?_
  filter_upwards [hi,modulate_ae z v,modulate_ae w v] with χ hχ h₁ h₂
  rw [h₁,h₂]
  rcases hχ with h|h
  · rw [indicator_of_notMem (notMem_compl_iff.mpr (show χ ∈ S from h)),h,mul_zero,inner_zero_left]
  · have hn : χ ∈ Sᶜ := show v χ ≠ 0 by rw [h]; norm_num
    rw [indicator_of_mem hn,h,mul_one,mul_one,real_inner_eq_re_inner ℂ,RCLike.inner_apply,ev_sub]

/-- The sequence of translated averages and its continuous spectral limit. -/
theorem Radial.project (hr : Radial μ) (h0 : (∫ χ, ev 1 χ ∂μ) = 0) :
    ∃ (m : ℕ → Mix) (F : A → H μ), UniformContinuous F ∧
      (∀ z : A, Tendsto (fun n => (m n).avg fun t => mode μ (z+t)) atTop (𝓝 (F z))) ∧
      ∀ z w : A, ‖z-w‖ = 1 → ⟪F z,F w⟫ = 0 := by
  obtain ⟨v,m,ht,hc,hi,hthin,hrs⟩ := hr.split
  refine ⟨m,fun z => modulate z v,hc,fun z => ?_,fun z w hw => ?_⟩
  · simp_rw [← modulate_avg]
    exact ((modulate z).continuous.tendsto v).comp ht
  · have hm : MeasurableSet {χ | v χ = 0} :=
      measurableSet_eq_fun (Lp.stronglyMeasurable v).measurable measurable_const
    have hu : ‖w-z‖ = 1 := by rwa [norm_sub_rev]
    have h := integral_add_compl hm (integrable_ev (w-z) μ)
    rw [hr.integral_unit hu,h0,hrs.integral_unit hu,hthin.zero hrs,zero_add] at h
    rw [inner_projected hi,h,Complex.zero_re]

end HN.Harm
