import Submission.FrameCalibrated16
import Submission.Scratch.TrueReads6
import Submission.GroupSpan29
import Submission.FlexCollapse18

/-! The intrinsic frame and both detecting groups for the literal calibrated physical laws. -/
noncomputable section
open MeasureTheory Set Erdos101 Erdos101.Ordinary29 Erdos101.FlexCollapse
open E101Calibrated1 E101GlobalBands1 E101LaneField1
namespace FW16.FramePhysical

/-- The sum of the two unboxed lane measures, without normalizing or taking a product. -/
abbrev pooled {p : Palette} {k : ℕ} (μ : (j : Fin 4) → Measure (Tag p k j))
    (put : Fin 2 → Fin 4) : Measure (Atom k) :=
  Measure.sum fun r : Fin 2 => (μ (put r)).map forget

private theorem onEvent {I J : Type*} {T : Sample I J} (h : rooted T) (i : I) :
    ∃ e j, T.edge e j = i := by
  obtain ⟨r, hr⟩ := h
  cases hr i with
  | refl => exact ⟨r, 0, rfl⟩
  | tail _ last => obtain ⟨e, _, j, hj⟩ := last; exact ⟨e, j, hj⟩

variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [AddAction Plane Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] [ErgodicVAdd Plane Ω P]
  {O : OrdinaryModel (AddMonoidHom.id Plane) P} {k : ℕ} {F : BoundedFrame3.Frame O.layout P k}
  {p : Palette} {S : Domain O}

/-- On a rooted calibrated domain, the actual slot spectra and true cell-event law supply
all frame and group-detection data; neither readouts nor spanning witnesses are inputs. -/
theorem physical_side (C : Controller F p S) (hd : ∀ᵐ x ∂S.law, rooted (S.model.layout.sample x)) :
    let μ := CalibratedLaw6.laneSpec S F p
    Side (CalibratedLaw6.unary S F p) (CalibratedLaw6.quartet S F) ∧
      (∀ j, NeZero (μ j)) ∧ AESpans (pooled μ (Fin.castAdd 2)) Prod.snd ∧
      AESpans (pooled μ (Fin.natAdd 2)) Prod.snd := by
  let μ := CalibratedLaw6.laneSpec S F p
  have hl := CalibratedLaw6.true_lanes C
  have side := calibrated_side C hl (CalibratedLaw6.true_quartets C) hd
  have hp : ∀ᵐ x ∂S.law, S.model.AllOnEvent x := by
    filter_upwards [hd] with x hx i hi
    obtain ⟨e, j, h⟩ := onEvent hx ⟨i, hi⟩
    exact ⟨e.val, e.property, j, congrArg Subtype.val h⟩
  have detects (put : Fin 2 → Fin 4) (hlt : put 0 < put 1) : AESpans (pooled μ put) Prod.snd :=
    GroupSpan29.group_detects S.model (S.frame F) μ (fun _ => forget)
      (fun _ => continuous_forget.measurable) Prod.snd measurable_snd (readTag S F p)
      (fun j q hq => (hl j q hq).mp) (.of_forall fun x i hi => congrArg Prod.snd (C.view_exact x i hi))
      hp put hlt
  exact ⟨side, neZero_of_connected hl hd, detects _ (by decide), detects _ (by decide)⟩

end FW16.FramePhysical
