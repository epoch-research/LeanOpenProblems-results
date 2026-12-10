import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Probability.UniformOn
import Mathlib.MeasureTheory.MeasurableSpace.NCard
import Mathlib.Dynamics.Ergodic.MeasurePreserving

/-!
# Uniform extension on a measurable field of finite nonempty subsets

`LabelField.law F μ` adjoins one label, uniformly conditional on the sample.
The base space is arbitrary and may carry an unnormalized measure. Fiber sizes
can vary and need only be finite and positive almost everywhere. The kernel
uses a fixed dummy label at exceptional samples, so it is Markov everywhere.
`LabelField.measurePreserving_lift` uses a bijection *only on the fibers*,
not on the ambient label spaces. `carrierLaw` removes the null off-fiber part.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace Erdos101.ComponentSelection

/-- Uniform on `s` when finite and nonempty; a fixed unit atom otherwise. -/
noncomputable def safeUniform {L : Type*} [MeasurableSpace L] [Inhabited L]
    (s : Set L) : Measure L := by
  classical
  exact if s.Finite ∧ s.Nonempty then uniformOn s else Measure.dirac default

theorem safeUniform_eq {L : Type*} [MeasurableSpace L] [Inhabited L] {s : Set L}
    (hs : s.Finite ∧ s.Nonempty) : safeUniform s = uniformOn s := by
  classical
  simp [safeUniform, hs]

/-- Only countably many sets differ from the default for a countable label space. -/
theorem measurable_safeUniform {L : Type*} [MeasurableSpace L] [Inhabited L] [Countable L] :
    Measurable (safeUniform (L := L)) := by
  classical
  apply (measurable_const (a := Measure.dirac (default : L))).measurable_of_countable_ne
  apply Countable.ofPred_finite.mono
  intro s hs
  by_contra hn
  change ¬s.Finite at hn
  exact hs (by simp [safeUniform, hn])

instance {L : Type*} [MeasurableSpace L] [MeasurableSingletonClass L] [Inhabited L] (s : Set L) :
    IsProbabilityMeasure (safeUniform s) := by
  classical
  by_cases h : s.Finite ∧ s.Nonempty
  · rw [safeUniform_eq h]
    exact isProbabilityMeasure_uniformOn h.1 h.2
  · simp only [safeUniform, if_neg h]
    infer_instance

/-- The finite-fiber formula, including events that are infinite sets of labels. -/
theorem uniformOn_eq_inv_mul_ncard {L : Type*} [MeasurableSpace L] [MeasurableSingletonClass L]
    {s : Set L} (hs : s.Finite) (t : Set L) :
    uniformOn s t = (s.ncard : ℝ≥0∞)⁻¹ * ((s ∩ t).ncard : ℝ≥0∞) := by
  rw [uniformOn, cond_apply hs.measurableSet, Measure.count_apply_finite _ hs,
    Measure.count_apply_finite _ (hs.inter_of_left _), ncard_eq_toFinset_card _ hs,
    ncard_eq_toFinset_card _ (hs.inter_of_left _)]

/-- Fiberwise transport of the uniform measure does not require global injectivity. -/
theorem measurePreserving_uniformOn {L M : Type*} [MeasurableSpace L] [MeasurableSingletonClass L]
    [MeasurableSpace M] [MeasurableSingletonClass M] {s : Set L} {t : Set M} {f : L → M}
    (hf : Measurable f) (hb : BijOn f s t) (hs : s.Finite) :
    MeasurePreserving f (uniformOn s) (uniformOn t) := by
  refine ⟨hf, ?_⟩
  ext u hu
  have hb' : BijOn f (s ∩ f ⁻¹' u) (t ∩ u) := hb.inter_mapsTo (mapsTo_preimage f u) inter_subset_right
  rw [Measure.map_apply hf hu, uniformOn_eq_inv_mul_ncard hs,
    uniformOn_eq_inv_mul_ncard (hb.finite_iff_finite.mp hs), hb.ncard_eq, hb'.ncard_eq]

/-- General change of variables for a sample-dependent fiber map on a composition-product. -/
theorem measurePreserving_skew {Ω Ξ L M : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    [MeasurableSpace L] [MeasurableSpace M] {μ : Measure Ω} {ν : Measure Ξ} [SFinite μ] [SFinite ν]
    {κ : Kernel Ω L} {η : Kernel Ξ M} [IsSFiniteKernel κ] [IsSFiniteKernel η]
    {T : Ω → Ξ} (hT : MeasurePreserving T μ ν) {f : Ω → L → M}
    (hf : Measurable (fun z : Ω × L => f z.1 z.2))
    (hb : ∀ᵐ w ∂μ, MeasurePreserving (f w) (κ w) (η (T w))) :
    MeasurePreserving (fun z : Ω × L => (T z.1, f z.1 z.2)) (μ ⊗ₘ κ) (ν ⊗ₘ η) := by
  have hm : Measurable (fun z : Ω × L => (T z.1, f z.1 z.2)) :=
    (hT.measurable.comp measurable_fst).prodMk hf
  refine ⟨hm, ?_⟩
  ext s hs
  rw [Measure.map_apply hm hs, Measure.compProd_apply (hm hs), Measure.compProd_apply hs,
    ← hT.lintegral_comp (Kernel.measurable_kernel_prodMk_left (κ := η) hs)]
  apply lintegral_congr_ae
  filter_upwards [hb] with w hw
  exact hw.measure_preimage (s := Prod.mk (T w) ⁻¹' s) (measurable_prodMk_left hs).nullMeasurableSet

/-- Coordinate-measurable field of subsets; no finiteness or measure in the data. -/
structure LabelField (Ω L : Type*) [MeasurableSpace Ω] where
  fiber : Ω → Set L
  measurable_mem : ∀ n, MeasurableSet {w | n ∈ fiber w}

namespace LabelField

variable {Ω Ξ L M : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]

variable (F : LabelField Ω L)

def Good (w : Ω) : Prop := (F.fiber w).Finite ∧ (F.fiber w).Nonempty

/-- Pull a field back to an event/flag space without changing its label convention. -/
def pullback {Z : Type*} [MeasurableSpace Z] (π : Z → Ω) (hπ : Measurable π) : LabelField Z L :=
  ⟨fun z => F.fiber (π z), fun n => hπ (F.measurable_mem n)⟩

theorem measurable_fiber : Measurable F.fiber :=
  measurable_set_iff.2 (fun n => measurableSet_setOfPred.1 (F.measurable_mem n))

theorem measurable_ncard [Countable L] : Measurable (fun w => (F.fiber w).ncard) :=
  _root_.measurable_ncard.comp F.measurable_fiber

theorem measurableSet_good [Countable L] : MeasurableSet {w | F.Good w} :=
  (F.measurable_fiber MeasurableSet.setOfPred_finite).inter <|
    (Measurable.exists fun n => measurableSet_setOfPred.mp (F.measurable_mem n)).setOf

variable [MeasurableSpace L] [MeasurableSingletonClass L] [Countable L]

/-- The actual space of eligible pairs; unlike the ambient product, it contains no spurious labels. -/
def graph : Set (Ω × L) := {z | z.2 ∈ F.fiber z.1}

theorem measurableSet_graph : MeasurableSet F.graph :=
  (measurable_from_prod_countable_left (f := fun z : Ω × L => z.2 ∈ F.fiber z.1)
    fun n => measurableSet_setOfPred.mp (F.measurable_mem n)).setOf

variable [Inhabited L]

noncomputable def kernel : Kernel Ω L :=
  ⟨fun w => safeUniform (F.fiber w), measurable_safeUniform.comp F.measurable_fiber⟩

instance : IsMarkovKernel F.kernel := ⟨fun _ => inferInstanceAs (IsProbabilityMeasure (safeUniform _))⟩

omit [MeasurableSingletonClass L] in
theorem kernel_eq {w : Ω} (hw : F.Good w) : F.kernel w = uniformOn (F.fiber w) := safeUniform_eq hw

/-- Product-coordinate version. Mathlib's probability/finite measure instances apply directly. -/
noncomputable abbrev law (μ : Measure Ω) : Measure (Ω × L) := μ ⊗ₘ F.kernel

theorem measurePreserving_fst (μ : Measure Ω) [SFinite μ] : MeasurePreserving Prod.fst (F.law μ) μ :=
  ⟨measurable_fst, Measure.fst_compProd _ _⟩

theorem ae_mem_graph {μ : Measure Ω} (h : ∀ᵐ w ∂μ, F.Good w) : ∀ᵐ z ∂F.law μ, z ∈ F.graph := by
  apply Measure.ae_compProd_of_ae_ae F.measurableSet_graph
  filter_upwards [h] with w hw
  rw [F.kernel_eq hw, ae_iff]
  exact (uniformOn_eq_zero_iff hw.1).2 <| inter_compl_self _

theorem kernel_singleton {w : Ω} (hw : F.Good w) {n : L} (hn : n ∈ F.fiber w) :
    F.kernel w {n} = ((F.fiber w).ncard : ℝ≥0∞)⁻¹ := by
  rw [F.kernel_eq hw, uniformOn_eq_inv_mul_ncard hw.1, inter_eq_right.mpr (singleton_subset_iff.mpr hn)]
  simp

/-- A nonempty target in a good fiber has conditional probability at least `1 / #fiber`. -/
theorem inv_ncard_le_kernel {w : Ω} (hw : F.Good w) {t : Set L} (ht : (F.fiber w ∩ t).Nonempty) :
    ((F.fiber w).ncard : ℝ≥0∞)⁻¹ ≤ F.kernel w t := by
  obtain ⟨n, hn, hnt⟩ := ht
  rw [← F.kernel_singleton hw hn]
  exact measure_mono (singleton_subset_iff.mpr hnt)

/-- The projected event law may be unnormalized. A positive mass of samples admitting a
retained witness produces positive extended event mass without a uniform bound on fiber size. -/
theorem law_pos {μ : Measure Ω} [SFinite μ] {E : Set Ω} {B : Set (Ω × L)}
    (hB : MeasurableSet B) (hE : 0 < μ E)
    (hw : ∀ᵐ w ∂μ, w ∈ E → F.Good w ∧ ∃ n ∈ F.fiber w, (w, n) ∈ B) :
    0 < F.law μ B := by
  rw [Measure.compProd_apply hB]
  apply lt_of_le_of_ne (bot_le)
  intro hz
  have hzero := (lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left (κ := F.kernel) hB)).1 hz.symm
  apply hE.ne'
  apply measure_eq_zero_iff_ae_notMem.2
  filter_upwards [hw, hzero] with w hwh hz' hmem
  obtain ⟨hg, n, hn, hnb⟩ := hwh hmem
  have hp := F.inv_ncard_le_kernel (t := Prod.mk w ⁻¹' B) hg ⟨n, hn, hnb⟩
  change F.kernel w (Prod.mk w ⁻¹' B) = 0 at hz'
  rw [hz'] at hp
  exact (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)) (nonpos_iff_eq_zero.mp hp)

/-- The extension transports along arbitrary base maps and measurable label maps that biject
eligible fibers a.e. No bijection, or even equivariance, is needed on a null set. -/
theorem measurePreserving_lift [MeasurableSpace M] [MeasurableSingletonClass M] [Countable M]
    [Inhabited M] (H : LabelField Ξ M) {μ : Measure Ω} {ν : Measure Ξ} [SFinite μ] [SFinite ν]
    {T : Ω → Ξ} (hT : MeasurePreserving T μ ν) {f : Ω → L → M} (hf : ∀ i, Measurable (f · i))
    (hgood : ∀ᵐ w ∂μ, F.Good w) (hb : ∀ᵐ w ∂μ, BijOn (f w) (F.fiber w) (H.fiber (T w))) :
    MeasurePreserving (fun z : Ω × L => (T z.1, f z.1 z.2)) (F.law μ) (H.law ν) := by
  apply measurePreserving_skew hT (measurable_from_prod_countable_left hf)
  filter_upwards [hgood, hb] with w hg hw
  have hg' : H.Good (T w) := ⟨hw.finite_iff_finite.mp hg.1, hg.2.image _ |>.mono hw.mapsTo.image_subset⟩
  rw [F.kernel_eq hg, H.kernel_eq hg']
  exact measurePreserving_uniformOn (measurable_of_countable _) hw hg.1

/-- The extension on the graph subtype, for exact (rather than mod-null) actions. -/
noncomputable def carrierLaw (μ : Measure Ω) : Measure F.graph := (F.law μ).comap Subtype.val

theorem measurePreserving_val {μ : Measure Ω} (h : ∀ᵐ w ∂μ, F.Good w) :
    MeasurePreserving Subtype.val (F.carrierLaw μ) (F.law μ) :=
  ⟨measurable_subtype_coe, (map_comap_subtype_coe F.measurableSet_graph _).trans
    (Measure.restrict_eq_self_of_ae_mem (F.ae_mem_graph h))⟩

theorem measurePreserving_base {μ : Measure Ω} [SFinite μ] (h : ∀ᵐ w ∂μ, F.Good w) :
    MeasurePreserving (fun z : F.graph => z.val.1) (F.carrierLaw μ) μ :=
  (F.measurePreserving_fst μ).comp (F.measurePreserving_val h)

theorem isProbabilityMeasure_carrierLaw {μ : Measure Ω} [IsProbabilityMeasure μ]
    (h : ∀ᵐ w ∂μ, F.Good w) : IsProbabilityMeasure (F.carrierLaw μ) :=
  ⟨((F.measurePreserving_base h).measure_preimage MeasurableSet.univ.nullMeasurableSet).trans measure_univ⟩

/-- Transfer an already measure-preserving ambient map to the representative subtypes. -/
theorem measurePreserving_subtypeLift [MeasurableSpace M] [MeasurableSingletonClass M] [Countable M]
    [Inhabited M] (H : LabelField Ξ M) {μ : Measure Ω} {ν : Measure Ξ}
    {U : Ω × L → Ξ × M} (hU : MeasurePreserving U (F.law μ) (H.law ν))
    (hg : ∀ᵐ w ∂μ, F.Good w) (hg' : ∀ᵐ v ∂ν, H.Good v) (hmem : MapsTo U F.graph H.graph) :
    MeasurePreserving (MapsTo.restrict _ _ _ hmem) (F.carrierLaw μ) (H.carrierLaw ν) := by
  have hm : Measurable (MapsTo.restrict _ _ _ hmem) :=
    (hU.measurable.comp measurable_subtype_coe).subtype_mk
  refine ⟨hm, (MeasurableEmbedding.subtype_coe H.measurableSet_graph).map_injective ?_⟩
  rw [Measure.map_map measurable_subtype_coe hm, (H.measurePreserving_val hg').map_eq]
  exact (hU.comp (F.measurePreserving_val hg)).map_eq

end LabelField
end Erdos101.ComponentSelection
