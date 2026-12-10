import Submission.MaxFlat24

/-! Upgrade a countable mod-null action and countably many a.e. data tests to
a pointwise invariant standard Borel model, before suspending to all real times. -/
noncomputable section
namespace E101Strict24
open Set Function Filter MeasureTheory E101MaxFlat24
variable {G X : Type*} [AddMonoid G] [Countable G] [MeasurableSpace X] {μ : Measure X} {T : G → X → X}

/-- Extract a strict Borel full-measure model. `good` need not even be measurable:
use a measurable envelope of its null complement. -/
theorem strict_core (hT : ∀ g, MeasurePreserving (T g) μ μ) (act0 : T 0 =ᵐ[μ] id)
    (act : ∀ g h, T g ∘ T h =ᵐ[μ] T (g+h)) {good : X → Prop} (hg : ∀ᵐ x ∂μ, good x) :
    ∃ C : Set X, MeasurableSet C ∧ (∀ᵐ x ∂μ, x ∈ C) ∧ (∀ g, MapsTo (T g) C C) ∧
      ∀ x ∈ C, good x ∧ T 0 x = x ∧ ∀ g h, T g (T h x) = T (g+h) x := by
  let P (x : X) := good x ∧ T 0 x = x ∧ ∀ g h, T g (T h x) = T (g+h) x
  have ht : ∀ᵐ x ∂μ, ∀ g h, T g (T h x) = T (g+h) x := ae_all_iff.mpr fun g => ae_all_iff.mpr (act g)
  have hh : ∀ᵐ x ∂μ, P x := hg.and (act0.and ht)
  obtain ⟨Z,hZsub,hZm,hZ0⟩ := exists_measurable_superset_of_null (ae_iff.mp hh)
  let D := Zᶜ
  have hD : MeasurableSet D := hZm.compl
  have hDμ : ∀ᵐ x ∂μ, x ∈ D := measure_eq_zero_iff_ae_notMem.mp hZ0
  have hDP : ∀ x ∈ D, P x := fun x hx => of_not_not (fun hn => hx (hZsub hn))
  let C := D ∩ ⋂ g, T g ⁻¹' D
  refine ⟨C, hD.inter (MeasurableSet.iInter fun g => (hT g).measurable hD), ?_, ?_, fun x hx => hDP x hx.1⟩
  · filter_upwards [hDμ,ae_all_iff.mpr (fun g => (hT g).quasiMeasurePreserving.ae hDμ)] with x hx hg
    exact ⟨hx,mem_iInter.mpr hg⟩
  · rintro g x ⟨hx,hgx⟩
    refine ⟨mem_iInter.mp hgx g, mem_iInter.mpr fun h => ?_⟩
    change T h (T g x) ∈ D
    rw [(hDP x hx).2.2]; exact mem_iInter.mp hgx _

variable {C : Set X}

def restrictMap (T : G → X → X) (h : ∀ g, MapsTo (T g) C C) (g : G) (x : C) : C := ⟨T g x,h g x.2⟩
def onCore (μ : Measure X) (C : Set X) : Measure C := μ.comap Subtype.val

omit [AddMonoid G] [Countable G] in
lemma core_factor (hC : MeasurableSet C) (hCμ : ∀ᵐ x ∂μ, x ∈ C) : MeasurePreserving Subtype.val (onCore μ C) μ :=
  ⟨measurable_subtype_coe,(map_comap_subtype_coe hC μ).trans (Measure.restrict_eq_self_of_ae_mem hCμ)⟩

omit [AddMonoid G] [Countable G] in
lemma prob_core [IsProbabilityMeasure μ] (hC : MeasurableSet C) (hCμ : ∀ᵐ x ∂μ, x ∈ C) : IsProbabilityMeasure (onCore μ C) := by
  constructor
  simpa only [preimage_univ, measure_univ] using (core_factor hC hCμ).measure_preimage (s := univ) MeasurableSet.univ.nullMeasurableSet

omit [AddMonoid G] [Countable G] in
lemma core_preserving (hC : MeasurableSet C) (hCμ : ∀ᵐ x ∂μ, x ∈ C) (h : ∀ g, MapsTo (T g) C C)
    (ht : ∀ g, MeasurePreserving (T g) μ μ) (g : G) : MeasurePreserving (restrictMap T h g) (onCore μ C) (onCore μ C) := by
  let p := onCore μ C
  have hf := core_factor hC hCμ
  have hu : Measurable (restrictMap T h g) := ((ht g).measurable.comp measurable_subtype_coe).subtype_mk
  refine ⟨hu,(MeasurableEmbedding.subtype_coe hC).map_injective ?_⟩
  rw [Measure.map_map measurable_subtype_coe hu,hf.map_eq]
  exact ((ht g).comp hf).map_eq

omit [AddMonoid G] [Countable G] in
lemma core_ergodic (hC : MeasurableSet C) (hCμ : ∀ᵐ x ∂μ, x ∈ C) (h : ∀ g, MapsTo (T g) C C)
    (he : JointErgodic μ T) : JointErgodic (onCore μ C) (restrictMap T h) := by
  intro s hs hi
  let u := (Subtype.val : C → X) '' s
  have hu : MeasurableSet u := (MeasurableEmbedding.subtype_coe hC).measurableSet_image.mpr hs
  have hmem (x : C) : (x:X) ∈ u ↔ x ∈ s := Subtype.val_injective.mem_set_image
  have hcoe {Q : X → Prop} : (∀ᵐ x ∂μ, Q x) ↔ ∀ᵐ (x : C) ∂onCore μ C, Q x := by
    simpa only [onCore, Measure.restrict_eq_self_of_ae_mem hCμ] using (ae_restrict_iff_subtype (μ := μ) (p := Q) hC)
  have ht (g : G) : T g ⁻¹' u =ᵐ[μ] u := by
    apply hcoe.mpr
    filter_upwards [(hi g).mem_iff] with x hx
    exact propext (((hmem (restrictMap T h g x)).trans hx).trans (hmem x).symm)
  rcases he u hu ht with hfull|hempty
  · exact Or.inl ((hcoe.mp hfull).mono fun x hx => (hmem x).mp hx)
  · exact Or.inr ((hcoe.mp hempty).mono fun x hx => (hmem x).not.mp hx)

#print axioms strict_core
#print axioms core_ergodic
end E101Strict24
