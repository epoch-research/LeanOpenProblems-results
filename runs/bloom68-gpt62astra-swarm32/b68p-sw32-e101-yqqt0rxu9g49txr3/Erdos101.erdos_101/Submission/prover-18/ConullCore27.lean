import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Strict conull restriction of a countable probability-preserving action
-/

namespace Erdos101.ConullCore
open MeasureTheory Filter Set

variable {G X : Type*} [MeasurableSpace X]

structure Core (μ : Measure X) (T : G → X → X) (p : X → Prop) where
  carrier : Set X
  measurableSet : MeasurableSet carrier
  conull : ∀ᵐ x ∂μ, x ∈ carrier
  preimage_eq : ∀ g, T g ⁻¹' carrier = carrier
  subset : carrier ⊆ {x | p x}

variable {μ : Measure X} {T : G → X → X} {p : X → Prop}

@[to_additive exists_add_core
/-- The invariant-core constructor for a strict additive action, in left-action order. -/]
theorem exists_core [Group G] [Countable G] (hT : ∀ g, MeasurePreserving (T g) μ μ)
    (h1 : ∀ x, T 1 x = x) (hmul : ∀ g h x, T (g * h) x = T g (T h x))
    (hp : ∀ᵐ x ∂μ, p x) : Nonempty (Core μ T p) := by
  obtain ⟨s, hμs, hs, hsp⟩ := hp.exists_measurable_mem
  refine ⟨⟨⋂ g, T g ⁻¹' s, MeasurableSet.iInter (fun g ↦ (hT g).measurable hs), ?_, ?_, ?_⟩⟩
  · simpa only [mem_iInter, mem_preimage] using ae_all_iff.mpr
      (fun g ↦ (hT g).quasiMeasurePreserving.ae (p := fun x ↦ x ∈ s) hμs)
  · intro h
    ext x
    simp only [mem_preimage, mem_iInter, ← hmul]
    exact ⟨fun hx g ↦ by simpa only [inv_mul_cancel_right] using hx (g * h⁻¹),
      fun hx g ↦ hx (g * h)⟩
  · intro x hx
    exact hsp x (by simpa only [mem_preimage, h1] using mem_iInter.mp hx (1 : G))


namespace Core
variable (C : Core μ T p)

theorem good (x : C.carrier) : p x := C.subset x.property

def act (g : G) (x : C.carrier) : C.carrier :=
  ⟨T g x, show (x : X) ∈ T g ⁻¹' C.carrier from (C.preimage_eq g).symm ▸ x.property⟩


@[to_additive]
theorem act_one [One G] (h1 : ∀ x, T 1 x = x) (x : C.carrier) : C.act 1 x = x :=
  Subtype.ext (h1 x)

@[to_additive]
theorem act_mul [Mul G] (hmul : ∀ g h x, T (g * h) x = T g (T h x))
    (g h : G) (x : C.carrier) : C.act (g * h) x = C.act g (C.act h x) :=
  Subtype.ext (hmul g h x)

noncomputable def measure : Measure C.carrier := μ.comap Subtype.val

theorem val_preserving : MeasurePreserving (Subtype.val : C.carrier → X) C.measure μ :=
  ⟨measurable_subtype_coe, (map_comap_subtype_coe C.measurableSet μ).trans
    (Measure.restrict_eq_self_of_ae_mem C.conull)⟩


theorem preserving (hT : ∀ g, MeasurePreserving (T g) μ μ) (g : G) :
    MeasurePreserving (C.act g) C.measure C.measure := by
  have hm : Measurable (C.act g) := ((hT g).measurable.comp measurable_subtype_coe).subtype_mk
  refine ⟨hm, (MeasurableEmbedding.subtype_coe C.measurableSet).map_injective ?_⟩
  rw [Measure.map_map measurable_subtype_coe hm, C.val_preserving.map_eq]
  exact ((hT g).comp C.val_preserving).map_eq





end Core



end Erdos101.ConullCore
