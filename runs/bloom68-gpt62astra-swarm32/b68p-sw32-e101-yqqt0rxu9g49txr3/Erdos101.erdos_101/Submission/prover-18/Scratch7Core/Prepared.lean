import Submission.Scratch7Core.PalmConnected
import Submission.Scratch7Core.OrdinaryErgodic

/-! # The ordinary ergodic connected lattice input to the rigidity and arithmetic stages

We bundle an ordinary model **on the same law** as its high-rate, connectivity and
stationary properties; the input is only an unpruned ordinary lattice model with positive
true-event intensity and genuine finite named cap approximation. No convergence of the
unmarked five-line pencil predicate is claimed or used.
-/

namespace Erdos101.Ordinary29
open Set MeasureTheory Relation

universe u

/-- The sample type may change (we select one component of the whole array).
Typeclass fields are part of the result, not assumptions on the original law. -/
structure Prepared where
  Ω : Type u
  [space : MeasurableSpace Ω]
  [standard : StandardBorelSpace Ω]
  [action : AddAction Site Ω]
  law : Measure Ω
  [probability : IsProbabilityMeasure law]
  [ergodic : ErgodicVAdd Site Ω law]
  model : OrdinaryModel lattice law
  c : ℝ
  pos : 0 < c
  connected : ∀ x, model.layout.ConnectedAt x
  rate : ∀ᵐ x ∂law, ∀ i ∈ model.layout.line x, model.layout.HighRate c x i

attribute [instance] Prepared.space Prepared.standard Prepared.action Prepared.probability Prepared.ergodic

/-- Source-level package for clients which do not need the concrete selected-fiber encoding. -/
theorem OrdinaryModel.exists_prepared {Ω : Type u} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [AddAction Site Ω] {P : Measure Ω} [IsProbabilityMeasure P] (O : OrdinaryModel lattice P) :
    Nonempty Prepared.{u} := by
  obtain ⟨K,hfin,_,rfl,_,hC,hr⟩ := O.exists_connected_high_rate_model
  let D := O.thinned K
  let := D.componentAction
  let := D.isProbabilityComponentLaw hfin
  let N := D.componentModel hfin
  obtain ⟨C,hν⟩ := N.exists_ergodic_countable hr
  exact ⟨{
    Ω := D.layout.Selected
    law := C.law
    model := C.model
    c := K.c
    pos := K.pos
    connected := hC
    rate := hν }⟩

/-- Alternative connectivity binder used by scalar/ray equality propagation. -/
theorem Layout.ConnectedAt.root {Ω : Type*} [MeasurableSpace Ω] {L : Layout Ω} {x : Ω}
    (h : L.ConnectedAt x) : ∃ e₀ : L.event x, ∀ i : L.line x,
      ReflTransGen (fun a b : L.line x => ∃ e, a ∈ range ((L.sample x).edge e) ∧
        b ∈ range ((L.sample x).edge e)) ((L.sample x).edge e₀ 0) i := by
  obtain ⟨e,he⟩ := h.event_nonempty
  exact ⟨⟨e,he⟩,fun _ => (h.joined _ _).to_reflTransGen⟩

/-- Convenient for integrators with a stationarization step and a separate exclusion. -/
theorem OrdinaryModel.false_of_no_prepared {Ω : Type u} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [AddAction Site Ω] {P : Measure Ω} [IsProbabilityMeasure P] (O : OrdinaryModel lattice P)
    (hexclude : ∀ _ : Prepared.{u}, False) : False := O.exists_prepared.elim hexclude

end Erdos101.Ordinary29
