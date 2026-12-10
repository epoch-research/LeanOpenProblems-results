import Mathlib
import Submission.P2Analytic.Representative

/-! # Regular open signs of a binary circle mask with a null mixed support

For each sign use the *complement of the support of the opposite fiber*.
When the mixed support is null this is the original fiber a.e.; in particular the
support of each fiber is the closure of its open representative. No topological
regularity of the original measurable fibers is assumed.
-/

noncomputable section
namespace HN3
open Set Filter MeasureTheory Measure
open scoped Topology

private theorem preimage_restricted_support
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [MeasurableSpace X] [MeasurableSpace Y] [OpensMeasurableSpace X] [OpensMeasurableSpace Y]
    (e : X ≃ₜ Y) {μ : Measure X} {ν : Measure Y} (hm : MeasurePreserving e μ ν)
    {A : Set Y} (hA : MeasurableSet A) :
    e ⁻¹' (ν.restrict A).support = (μ.restrict (e ⁻¹' A)).support := by
  have hmeas {U : Set Y} (hU : IsOpen U) :
      μ.restrict (e ⁻¹' A) (e ⁻¹' U) = ν.restrict A U := by
    rw [Measure.restrict_apply (hU.preimage e.continuous).measurableSet,
      Measure.restrict_apply hU.measurableSet, ← preimage_inter]
    exact hm.measure_preimage (hU.measurableSet.inter hA).nullMeasurableSet
  ext x
  simp only [mem_preimage, Measure.support_eq_forall_isOpen, mem_ofPred_eq]
  constructor
  · intro hx U hxU hU
    have ho := e.isOpenMap U hU
    have := hx (e '' U) (mem_image_of_mem e hxU) ho
    rwa [← hmeas ho, Set.preimage_image_eq _ e.injective] at this
  · intro hx U hxU hU
    rw [← hmeas hU]
    exact hx (e ⁻¹' U) hxU (hU.preimage e.continuous)

/-- The sign representatives and all the (unframed) topological inputs needed by
ribbon transport. `left` and `right` are exact equivalences, not a.e. statements. -/
structure OpenSigns [MeasurableSpace Circle] (μ : Measure Circle) (b : Circle → Bool)
    (r : Circle) where
  U : Set Circle
  V : Set Circle
  openU : IsOpen U
  openV : IsOpen V
  nonemptyU : U.Nonempty
  nonemptyV : V.Nonempty
  disjoint : Disjoint U V
  dense : Dense (U ∪ V)
  boundary : (U ∪ V)ᶜ ⊆ closure U ∩ closure V
  left (z : Circle) : r*z ∈ U ↔ z ∈ V
  right (z : Circle) : r*z ∈ V ↔ z ∈ U
  aeU : {u | b u = false} =ᵐ[μ] U
  aeV : {u | b u = true} =ᵐ[μ] V

variable [MeasurableSpace Circle] [BorelSpace Circle]
variable {μ : Measure Circle} [μ.IsHaarMeasure]

/-- A Borel binary mask flipped by a rotation, with Haar-null shared essential support,
is represented by open signs with the exact rotation and two-sided boundary properties. -/
theorem exists_openSigns {b : Circle → Bool} {r : Circle} (hb : Measurable b)
    (hflip : ∀ z, b (r*z) = !(b z))
    (hnull : μ ((μ.restrict {u | b u = true}).support ∩
                 (μ.restrict {u | b u = false}).support) = 0) : Nonempty (OpenSigns μ b r) := by
  classical
  let A (i : Bool) := {z | b z = i}
  let K (i : Bool) := (μ.restrict (A i)).support
  let W (i : Bool) := (K (!i))ᶜ
  have hA (i) : MeasurableSet (A i) := hb (measurableSet_singleton i)
  have hAc (i) : (A i)ᶜ = A (!i) := by
    ext x; change b x ≠ i ↔ b x = !i; cases b x <;> cases i <;> decide
  have hcover : K false ∪ K true = univ := by
    change (μ.restrict (A false)).support ∪ (μ.restrict (A true)).support = univ
    have heq : (A false)ᶜ = A true := hAc false
    rw [← Measure.support_add, ← heq, Measure.restrict_add_restrict_compl (hA _),
      Measure.support_eq_univ]
  have hWA (i) : A i =ᵐ[μ] W i := by
    have hmem (j) : ∀ᵐ x ∂μ, x ∈ A j → x ∈ K j :=
      (ae_restrict_iff' (hA j)).mp Measure.support_mem_ae
    have hn : ∀ᵐ x ∂μ, x ∉ K true ∩ K false := measure_eq_zero_iff_ae_notMem.mp hnull
    apply Filter.Eventually.set_eq
    filter_upwards [hmem i, hmem (!i), hn] with x hx hx' hn
    change x ∈ A i ↔ x ∉ K (!i)
    constructor
    · intro ha hki
      have hi := hx ha
      cases i <;> first | exact hn ⟨hi,hki⟩ | exact hn ⟨hki,hi⟩
    · intro hn'
      by_contra ha
      apply hn' (hx' _)
      rwa [← hAc]
  have hopen (i) : IsOpen (W i) := Measure.isOpen_compl_support
  have hd : Disjoint (W false) (W true) := by
    refine disjoint_left.mpr fun x h₁ h₂ ↦ ?_
    have h : x ∈ K false ∪ K true := hcover.symm ▸ Set.mem_univ x
    exact h.elim h₂ h₁
  have hden : Dense (W false ∪ W true) := by
    apply MeasureTheory.Measure.dense_of_ae (μ := μ)
    filter_upwards [(hWA false).mem_iff, (hWA true).mem_iff] with z hf ht
    cases h : b z
    · exact Or.inl (hf.mp h)
    · exact Or.inr (ht.mp h)
  have hc (i) : K i ⊆ closure (W i) := by
    change (μ.restrict (A i)).support ⊆ _
    rw [Measure.restrict_congr_set (hWA _)]
    exact (Measure.support_restrict_subset (μ := μ)).trans inter_subset_left
  have hbd : (W false ∪ W true)ᶜ ⊆ closure (W false) ∩ closure (W true) := by
    intro x hx
    have hf : x ∉ W false := fun h ↦ hx (.inl h)
    have ht : x ∉ W true := fun h ↦ hx (.inr h)
    exact ⟨hc false (not_not.mp ht), hc true (not_not.mp hf)⟩
  let e := Homeomorph.mulLeft r
  have he : MeasurePreserving e μ μ := measurePreserving_mul_left μ r
  have hk (i) (z : Circle) : r*z ∈ K i ↔ z ∈ K (!i) := by
    change z ∈ e ⁻¹' (μ.restrict (A i)).support ↔ _
    rw [preimage_restricted_support e he (hA i)]
    have heA : e ⁻¹' A i = A (!i) := by
      ext x; change b (r*x) = i ↔ b x = !i
      rw [hflip x]; cases b x <;> cases i <;> decide
    rw [heA]
  have hwrot (i) (z : Circle) : r*z ∈ W i ↔ z ∈ W (!i) := (hk (!i) z).not
  have hne : (W false).Nonempty ∧ (W true).Nonempty := by
    obtain ⟨z, hz | hz⟩ := hden.nonempty
    · exact ⟨⟨z,hz⟩, ⟨r*z, (hwrot true z).mpr hz⟩⟩
    · exact ⟨⟨r*z, (hwrot false z).mpr hz⟩, ⟨z,hz⟩⟩
  exact ⟨⟨_, _, hopen _, hopen _, hne.1, hne.2, hd, hden, hbd, hwrot false, hwrot true,
    hWA false, hWA true⟩⟩
end HN3
