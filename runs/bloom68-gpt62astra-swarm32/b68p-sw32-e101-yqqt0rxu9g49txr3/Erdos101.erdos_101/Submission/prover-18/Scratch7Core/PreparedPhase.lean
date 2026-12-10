import Submission.Scratch7Core.Prepared
import Submission.OrdinarySuspend24
import Submission.E22Palm.OrdinaryIntervals
import Submission.Scratch.RulerFlex12

/-! # The phase suspension of a prepared lattice model

The ordinary model, the action and all almost-everywhere conclusions below use the one
law `E101Susp24.phase.prod A.law`. Rerooting changes neither the true parent incidences
nor the inequality of their two physical times. In particular the same finite seed works;
there is no resampling or measurable choice of seeds. -/

namespace Erdos101.Ordinary29
open MeasureTheory
open E101Susp24 (Phase phase point)
open scoped E101Ord24

namespace Sample
variable {I J : Type*} (D : Sample I J)

abbrev phaseParents : RulerSeed.Rule I :=
  RulerSeed.fourParents (fun e => Set.range (D.edge e)) (fun i => (D.coeff i).1)
    (fun e => (D.pos e).1)

/-- Definitionally `ChartClosure29.Ruler D`, without importing the arithmetic descent API. -/
abbrev phaseRuler : Prop := ∃ S : Finset I, ∀ i, RulerSeed.Reached S D.phaseParents i

/-- Under any real change of origin the entire parent rule is unchanged. -/
theorem phaseParents_reroot (v : Plane) : (D.reroot v).phaseParents = D.phaseParents := by
  funext i a b c d
  apply propext
  change (∃ e f, (D.pos e).1 - v.1 ≠ (D.pos f).1 - v.1 ∧ _ ∧ _) ↔ _
  simp only [ne_eq, sub_left_inj]
  rfl

theorem reached_reroot_iff (v : Plane) (S : Finset I) (i : I) :
    RulerSeed.Reached S (D.reroot v).phaseParents i ↔ RulerSeed.Reached S D.phaseParents i := by
  rw [phaseParents_reroot]

theorem phaseRuler_reroot_iff (v : Plane) : (D.reroot v).phaseRuler ↔ D.phaseRuler := by
  simp only [phaseRuler, phaseParents_reroot]

/-- The full scalar affine-on-true-rows space, with no boundedness assumption. -/
noncomputable abbrev phaseFlex := RulerBridge.flexSpace (fun e => Set.range (D.edge e)) (fun i => (D.coeff i).1)

theorem phaseFlex_reroot (v : Plane) : (D.reroot v).phaseFlex = D.phaseFlex := rfl

end Sample

namespace Prepared
variable (A : Prepared)

noncomputable abbrev phaseModel : OrdinaryModel (AddMonoidHom.id Plane) (phase.prod A.law) :=
  E101Ord24.model A.model

theorem phase_ergodic : ErgodicVAdd Plane (Phase × A.Ω) (phase.prod A.law) :=
  E101Ord24.ergodic A.model

theorem phase_preserving (v : Plane) :
    MeasurePreserving (v +ᵥ · : Phase × A.Ω → _) (phase.prod A.law) (phase.prod A.law) :=
  A.phaseModel.preserving v

theorem phase_connected (z : Phase × A.Ω) : A.phaseModel.layout.ConnectedAt z :=
  ⟨(A.connected z.2).line_nonempty, (A.connected z.2).event_nonempty, (A.connected z.2).joined⟩

/-- Pointwise in the phase: rebase both signed clock limits on the actual event names. -/
theorem phase_highRate (z : Phase × A.Ω) {i : ℕ} {c : ℝ} (h : A.model.layout.HighRate c z.2 i) :
    A.phaseModel.layout.HighRate c z i :=
  h.rebase (L := A.model.layout) (L' := A.phaseModel.layout) (ω := z.2) (y := z) (i := i) (j := i)
    (Equiv.refl ℕ) (point z.1).1 (fun _ => Iff.rfl) (fun _ _ => rfl) (fun _ _ => Iff.rfl)

theorem phase_rate : ∀ᵐ z ∂phase.prod A.law, ∀ i ∈ A.phaseModel.layout.line z,
    A.phaseModel.layout.HighRate A.c z i := by
  filter_upwards [(measurePreserving_snd (μ := phase)).quasiMeasurePreserving.ae A.rate] with z hz i hi
  exact A.phase_highRate z (hz i hi)

theorem phase_ruler (hr : ∀ᵐ x ∂A.law, (A.model.layout.sample x).phaseRuler) :
    ∀ᵐ z ∂phase.prod A.law, (A.phaseModel.layout.sample z).phaseRuler := by
  filter_upwards [(measurePreserving_snd (μ := phase)).quasiMeasurePreserving.ae hr] with z hz
  exact ((A.model.layout.sample z.2).phaseRuler_reroot_iff (point z.1)).mpr hz

/-- Directly on the upstairs live labels: slopes and edges (hence the flex space) agree by `rfl`. -/
theorem phase_finiteDim (hr : ∀ᵐ x ∂A.law, (A.model.layout.sample x).phaseRuler) :
    ∀ᵐ z ∂phase.prod A.law, FiniteDimensional ℝ (A.phaseModel.layout.sample z).phaseFlex := by
  filter_upwards [(measurePreserving_snd (μ := phase)).quasiMeasurePreserving.ae hr] with z hz
  obtain ⟨S, hS⟩ := hz
  change FiniteDimensional ℝ (A.model.layout.sample z.2).phaseFlex
  exact RulerBridge.finiteDimensional_of_supported hS le_rfl

end Prepared
end Erdos101.Ordinary29
