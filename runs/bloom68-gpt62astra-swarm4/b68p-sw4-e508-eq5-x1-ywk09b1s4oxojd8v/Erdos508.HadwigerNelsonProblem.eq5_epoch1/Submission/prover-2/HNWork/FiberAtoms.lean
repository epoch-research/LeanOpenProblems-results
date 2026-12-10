import Submission.HNWork.FiberConditional
import Submission.HNWork.FiberLevels

/-! # Atomic and diffuse restrictions of a stationary law -/
noncomputable section
open Set Function Filter MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory
namespace HNWork.GD
open HNWork.Dual HNWork.GaussianTower HNWork.Fiber

variable (μ : Measure Y) [IsFiniteMeasure μ]

/-- Use full-mass atoms for a literally (not just essentially) injective graph. -/
def atomGraph : Set Y := {x | mass μ P x = 1}

theorem measurableSet_atomGraph : MeasurableSet (atomGraph μ) :=
  measurableSet_eq_fun (measurable_mass _ _ continuous_P.measurable) measurable_const

theorem injOn_atomGraph : InjOn P (atomGraph μ) := by
  intro x hx z hz he
  change Law μ P (P x) {x} = 1 at hx
  change Law μ P (P z) {z} = 1 at hz
  rw [← he] at hz
  have h₁ : ∀ᵐ u ∂Law μ P (P x), u = x := (mem_ae_iff_prob_eq_one (measurableSet_singleton x)).2 hx
  have h₂ : ∀ᵐ u ∂Law μ P (P x), u = z := (mem_ae_iff_prob_eq_one (measurableSet_singleton z)).2 hz
  obtain ⟨u,hu,hv⟩ := (h₁.and h₂).exists
  exact (show u = x from hu).symm.trans hv

theorem atomGraph_determined : Determined (μ.restrict (atomGraph μ)) := by
  let A := atomGraph μ
  have : StandardBorelSpace A := (measurableSet_atomGraph μ).standardBorel
  let f : A → Y0 := fun x ↦ P x.val
  have hf : MeasurableEmbedding f := (continuous_P.measurable.comp measurable_subtype_coe).measurableEmbedding
    (fun x z h ↦ Subtype.ext (injOn_atomGraph μ x.property z.property h))
  obtain ⟨g, hg, he⟩ := hf.exists_measurable_extend (g := (Subtype.val : A → Y)) measurable_subtype_coe (fun _ ↦ inferInstance)
  exact ⟨g, hg, (ae_restrict_mem (measurableSet_atomGraph μ)).mono fun x hx ↦ congrFun he ⟨x,hx⟩⟩

theorem mass_zero_or_one (hμ : Invariant μ) : ∀ᵐ x ∂μ, mass μ P x = 0 ∨ mass μ P x = 1 := by
  have h (n : ℕ) := stationary_refine μ P continuous_P.measurable (V^[n]) (hμ.1.iterate n)
    (injective_V.iterate n) (refine_V n)
  filter_upwards [ae_all_iff.2 h] with x hx
  apply or_iff_not_imp_left.mpr; intro hpos
  apply (mem_ae_iff_prob_eq_one (measurableSet_singleton x)).mp
  filter_upwards [ae_all_iff.2 fun n ↦ (hx n).2 hpos] with z hz using separate_levels _ _ hz

private theorem stationary_restrictions (F : Y → Y) (hF : MeasurePreserving F μ μ) (hi : Injective F)
    (href : ∀ x z, P (F x) = P (F z) → P x = P z) :
    MeasurePreserving F (μ.restrict (atomGraph μ)) (μ.restrict (atomGraph μ)) ∧
    MeasurePreserving F (μ.restrict (atomGraph μ)ᶜ) (μ.restrict (atomGraph μ)ᶜ) := by
  have h : F ⁻¹' atomGraph μ =ᵐ[μ] atomGraph μ := by
    filter_upwards [stationary_refine μ P continuous_P.measurable F hF hi href] with x hx
    change (mass μ P (F x) = 1) = (mass μ P x = 1); rw [hx.1]
  have ra := hF.restrict_preimage (measurableSet_atomGraph μ)
  have rd := hF.restrict_preimage (measurableSet_atomGraph μ).compl
  rw [Measure.restrict_congr_set h] at ra
  rw [preimage_compl, Measure.restrict_congr_set h.compl] at rd
  exact ⟨ra,rd⟩

theorem atomGraph_invariants (hμ : Invariant μ) : Invariant (μ.restrict (atomGraph μ)) ∧
    Invariant (μ.restrict (atomGraph μ)ᶜ) := by
  have hv := stationary_restrictions μ V hμ.1 injective_V (refine_V 1)
  have hw := stationary_restrictions μ W hμ.2 injective_W refine_W
  exact ⟨⟨hv.1,hw.1⟩,⟨hv.2,hw.2⟩⟩

/-- Unnormalized kernel of the diffuse part, keeping the original base measure. -/
abbrev diffuseLaw := (Law μ P).restrict (measurableSet_atomGraph μ).compl

theorem diffuse_comp : diffuseLaw μ ∘ₘ μ.map P = μ.restrict (atomGraph μ)ᶜ := by
  ext s hs
  rw [Measure.bind_apply hs (Kernel.aemeasurable _), Measure.restrict_apply hs]
  simp_rw [Kernel.restrict_apply' _ _ _ hs]
  rw [← Measure.bind_apply (hs.inter (measurableSet_atomGraph μ).compl) (Kernel.aemeasurable _)]
  exact congrArg (fun m : Measure Y ↦ m _) (law_comp μ P continuous_P.measurable)

/-- Two conditionally independent diffuse samples agree on `B₀` and are distinct. -/
theorem diffuse_pair_support (hμ : Invariant μ) :
    ∀ᵐ u : Y × Y ∂((diffuseLaw μ ×ₖ diffuseLaw μ) ∘ₘ μ.map P), P u.1 = P u.2 ∧ u.1 ≠ u.2 := by
  have hS : MeasurableSet {u : Y × Y | P u.1 = P u.2 ∧ u.1 ≠ u.2} :=
    (measurableSet_eq_fun (continuous_P.measurable.comp measurable_fst)
      (continuous_P.measurable.comp measurable_snd)).inter (measurableSet_eq_fun measurable_fst measurable_snd).compl
  apply Measure.ae_comp_of_ae_ae hS
  have h01 : ∀ᵐ y ∂μ.map P, ∀ᵐ x ∂Law μ P y, mass μ P x = 0 ∨ mass μ P x = 1 := by
    apply Measure.ae_ae_of_ae_comp (κ := Law μ P)
    rw [law_comp μ P continuous_P.measurable]; exact mass_zero_or_one μ hμ
  filter_upwards [law_fiber μ P continuous_P.measurable, h01] with y hy hz
  rw [Kernel.prod_apply, Measure.ae_prod_iff_ae_ae hS]
  have hD : ∀ᵐ x ∂diffuseLaw μ y, P x = y ∧ (diffuseLaw μ y) {x} = 0 := by
    rw [Kernel.restrict_apply, ae_restrict_iff' (measurableSet_atomGraph μ).compl]
    filter_upwards [hy,hz] with x hx hp ha
    refine ⟨hx, ?_⟩
    rw [Measure.restrict_apply (measurableSet_singleton _)]
    apply measure_mono_null inter_subset_left
    change mass μ P x ≠ 1 at ha
    have hh := hp.resolve_right ha
    change Law μ P (P x) {x} = 0 at hh
    rwa [hx] at hh
  filter_upwards [hD] with x hx
  have hn : ∀ᵐ z ∂diffuseLaw μ y, x ≠ z := by simpa [ae_iff, eq_comm] using hx.2
  filter_upwards [hD,hn] with z hz hn using ⟨hx.1.trans hz.1.symm,hn⟩

end HNWork.GD
