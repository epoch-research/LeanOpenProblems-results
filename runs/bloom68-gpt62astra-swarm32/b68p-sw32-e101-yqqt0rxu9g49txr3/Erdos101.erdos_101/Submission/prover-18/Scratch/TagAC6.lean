import Submission.Scratch.TagLine6

/-! # Which unary tag laws are seen on slots of the true quartets?

The positive cell intensity and incidence give absolute continuity in one direction. To
reverse the implication every surviving name must have a true marked event somewhere. The
two masses need not agree, and there is no assertion of product structure of a true event.
-/
noncomputable section
open MeasureTheory Set Function Filter
open scoped ENNReal
namespace Erdos101.Ordinary29.OrdinaryModel

variable {Ω Γ A B : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
  [AddGroup Γ] [MeasurableSpace Γ] [AddAction Γ Ω] {v : Γ →+ Plane}
  {P : Measure Ω} [IsProbabilityMeasure P] (D : OrdinaryModel v P)
  [MeasurableSpace A] [MeasurableSpace B] {f : Ω → ℕ → B} {g : Ω → ℕ → A}

/-- No unused lines. Only a.e. incidence is needed, not a clock, rate or name selection. -/
def AllOnEvent (x : Ω) : Prop := ∀ i ∈ D.layout.line x, ∃ e ∈ D.layout.event x, ∃ k, D.layout.edge x e k = i

/-- Test an unboxed, measurable slot-tag predicate using the native tagged spectrum. -/
theorem ae_unbox_iff_all (j : Fin 4) (hg : ∀ i, Measurable (g · i))
    (hlift : ∃ ι : Site → Γ, ∀ s, v (ι s) = lattice s) (hc : ∀ t, ∀ᵐ x ∂P, D.SlotCovAt j g t x)
    {forget : A → B} (hm : Measurable forget)
    (hmatch : ∀ᵐ x ∂P, ∀ i ∈ D.layout.line x, D.layout.slot x i = j → forget (g x i) = f x i)
    {q : B → Prop} (hq : MeasurableSet {b | q b}) :
    (∀ᵐ a ∂(D.slotSpectrum j hg).map forget, q a) ↔
      ∀ᵐ x ∂P, ∀ i ∈ D.layout.line x, D.layout.slot x i = j → q (f x i) := by
  rw [ae_map_iff hm.aemeasurable hq, D.ae_slotSpectrum_iff_all j hg hlift hc (q := fun a ↦ q (forget a)) (hm hq)]
  apply Filter.eventually_congr
  filter_upwards [hmatch] with x hx
  exact forall_congr' fun i ↦ forall_congr' fun hi ↦ forall_congr' fun hj ↦ by rw [hx i hi hj]

/-- The e-th true quartet supplies one actual parent in each slot: null unary tests
stay null at every event. No reverse incidence/ergodicity required. -/
theorem eventSlot_ac_unbox (j : Fin 4) (hf : ∀ i, Measurable (f · i)) (hg : ∀ i, Measurable (g · i))
    (hlift : ∃ ι : Site → Γ, ∀ s, v (ι s) = lattice s) (hc : ∀ t, ∀ᵐ x ∂P, D.SlotCovAt j g t x)
    {forget : A → B} (hm : Measurable forget)
    (hmatch : ∀ᵐ x ∂P, ∀ i ∈ D.layout.line x, D.layout.slot x i = j → forget (g x i) = f x i) :
    (D.eventLaw f).map (fun w ↦ w j) ≪ (D.slotSpectrum j hg).map forget := by
  apply Measure.AbsolutelyContinuous.mk
  intro E hE he
  have h : ∀ᵐ a ∂(D.slotSpectrum j hg).map forget, a ∉ E := by simpa only [ae_iff,not_not,ofPred_mem_eq] using he
  have h' := (D.ae_unbox_iff_all j hg hlift hc hm hmatch hE.compl).1 h
  rw [Measure.map_apply (measurable_pi_apply j) hE, D.eventLaw_null_iff_cell hf ((measurable_pi_apply j) hE)]
  filter_upwards [h'] with x hx e he
  have he' := (D.layout.mem_cell.mp he).1
  exact hx _ (D.layout.live x e he' j) (D.types x e he' j)

/-- Conversely, on a participating core, each true j-name occurs on at least one true
quartet in its j-th slot. Whole-plane support, not domination by event counts in a bounded
box near that line's intercept, is used. -/
theorem unbox_ac_eventSlot (j : Fin 4) (hf : ∀ i, Measurable (f · i)) (hg : ∀ i, Measurable (g · i))
    (hlift : ∃ ι : Site → Γ, ∀ s, v (ι s) = lattice s) (hc : ∀ t, ∀ᵐ x ∂P, D.SlotCovAt j g t x)
    (hfCov : ∀ t, ∀ᵐ x ∂P, D.EventTagCovAt f t x) (hpart : ∀ᵐ x ∂P, D.AllOnEvent x)
    {forget : A → B} (hm : Measurable forget)
    (hmatch : ∀ᵐ x ∂P, ∀ i ∈ D.layout.line x, D.layout.slot x i = j → forget (g x i) = f x i) :
    (D.slotSpectrum j hg).map forget ≪ (D.eventLaw f).map (fun w ↦ w j) := by
  apply Measure.AbsolutelyContinuous.mk
  intro E hE he
  rw [Measure.map_apply (measurable_pi_apply j) hE,
    D.eventLaw_ae_all hf hlift hfCov ((measurable_pi_apply j) hE)] at he
  have hn : ∀ᵐ x ∂P, ∀ i ∈ D.layout.line x, D.layout.slot x i = j → f x i ∉ E := by
    filter_upwards [he,hpart] with x hx hp i hi hj
    obtain ⟨e,he,k,hk⟩ := hp i hi
    have hkj := D.types x e he k
    rw [hk,hj] at hkj
    subst k
    have h := hx e he
    simpa only [mem_preimage, eventTuple, hk] using h
  have h' := (D.ae_unbox_iff_all j hg hlift hc hm hmatch hE.compl).2 hn
  simpa only [ae_iff,not_not,ofPred_mem_eq] using h'

/-- Every slot of a true positive-intensity four-event carries positive unary intensity. -/
theorem slotSpectrum_pos_of_event (j : Fin 4) (hf : ∀ i, Measurable (f · i)) (hg : ∀ i, Measurable (g · i))
    (hlift : ∃ ι : Site → Γ, ∀ s, v (ι s) = lattice s) (hc : ∀ t, ∀ᵐ x ∂P, D.SlotCovAt j g t x)
    {forget : A → B} (hm : Measurable forget)
    (hmatch : ∀ᵐ x ∂P, ∀ i ∈ D.layout.line x, D.layout.slot x i = j → forget (g x i) = f x i) :
    0 < D.slotSpectrum j hg univ := by
  have h := D.eventSlot_ac_unbox j hf hg hlift hc hm hmatch
  by_contra! hn
  have he0 : (D.eventLaw f).map (fun w ↦ w j) univ = 0 := h (by simpa [Measure.map_apply hm] using hn.antisymm zero_le)
  exact (D.eventLaw_univ_pos hf).ne' <| by simpa [Measure.map_apply (measurable_pi_apply j)] using he0

/-- The sum of the unboxed lane laws (possibly from different measurable spaces) retains
null tests on each lane, in contrast to forgetting tags before evaluating a pair product. -/
theorem slots_ac_total {Λ : Measure (Fin 4 → B)} (ν : Fin 4 → Measure B)
    (hs : ∀ j, Λ.map (fun w ↦ w j) ≪ ν j) : ∀ j, Λ.map (fun w ↦ w j) ≪ Measure.sum ν := by
  intro j
  apply Measure.AbsolutelyContinuous.mk
  intro E hE he
  rw [Measure.sum_apply _ hE, ENNReal.tsum_eq_zero] at he
  exact hs j (he j)

theorem total_ac_eventSlots {Λ : Measure (Fin 4 → B)} (ν : Fin 4 → Measure B)
    (hs : ∀ j, ν j ≪ Λ.map (fun w ↦ w j)) : Measure.sum ν ≪ Measure.sum (fun j ↦ Λ.map (fun w ↦ w j)) := by
  apply Measure.AbsolutelyContinuous.mk
  intro E hE he
  rw [Measure.sum_apply _ hE, ENNReal.tsum_eq_zero] at he ⊢
  exact fun j ↦ hs j (he j)

end Erdos101.Ordinary29.OrdinaryModel
