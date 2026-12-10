import Submission.Calibrated1
import Submission.Scratch.TagAC6

/-! # True quartet intensity on the unboxed physical frame types

These are the single, unnormalized `ν` and `Λ` on the calibrated component itself. No
sampling of a second realization, no products of rich neighbors and no assumed positivity of a
particular angle bin occur here. Only the reverse AC needs participating active names.
-/
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal
namespace Erdos101.CalibratedLaw6
open Ordinary29 E101LaneField1 E101Calibrated1 E101GlobalBands1 Ordinary29.OrdinaryModel
variable {Ω Γ : Type*} [AddGroup Γ] [MeasurableSpace Γ] [MeasurableSpace Ω]
  [StandardBorelSpace Ω] [AddAction Γ Ω] {v : Γ →+ Plane} {P : Measure Ω} [IsProbabilityMeasure P]
  {O : OrdinaryModel v P} {k : ℕ} (S : Domain O) (F : BoundedFrame3.Frame O.layout P k) (p : Palette)

abbrev unboxed (x : S.Space) (i : ℕ) : Atom k := (S.model.layout.m x i,(S.frame F).rows x i)

theorem unboxed_meas (i : ℕ) : Measurable (unboxed S F · i) :=
  (S.model.layout.hm i).prodMk ((measurable_pi_apply i).comp (S.frame F).rows_meas)

abbrev laneSpec (j : Fin 4) : Measure (Tag p k j) := S.model.slotSpectrum j
  (measurable_view S.model.layout p _ (S.frame F).rows_meas j)

abbrev unary : Measure (Atom k) := Measure.sum <| fun j ↦ (laneSpec S F p j).map forget

abbrev quartet : Measure (Fin 4 → Atom k) := S.model.eventLaw (unboxed S F)

theorem quartet_finite : IsFiniteMeasure (quartet S F) := S.model.eventLaw_isFiniteMeasure (unboxed_meas S F)

theorem quartet_pos : 0 < quartet S F univ := S.model.eventLaw_univ_pos (unboxed_meas S F)

theorem unary_finite : IsFiniteMeasure (unary S F p) := by
  let : ∀ j, IsFiniteMeasure (laneSpec S F p j) := fun j ↦ S.model.slotSpectrum_finite j _
  unfold unary
  infer_instance

variable {S F p} (C : Controller F p S) (hlift : ∃ ι : Site → Γ, ∀ s, v (ι s) = lattice s)

include C

theorem native_cov (j : Fin 4) (t : Γ) :
    ∀ᵐ x ∂S.law, S.model.SlotCovAt j (view S.model.layout p (S.frame F).rows j) t x :=
  ae_of_all _ fun x i hi _ ↦ C.view_cov _ _ x i hi

theorem unboxed_cov (t : Γ) : ∀ᵐ x ∂S.law, S.model.EventTagCovAt (unboxed S F) t x :=
  ae_of_all _ fun x i hi ↦ Prod.ext (S.model.m_cov _ x i hi) (C.rows_cov t x i hi)

theorem native_exact (j : Fin 4) : ∀ᵐ x ∂S.law, ∀ i ∈ S.model.layout.line x, S.model.layout.slot x i = j →
    forget (view S.model.layout p (S.frame F).rows j x i) = unboxed S F x i := by
  apply ae_of_all
  rintro x i hi rfl
  exact C.view_exact x i hi

include hlift

theorem ae_quartet_iff_all {q : (Fin 4 → Atom k) → Prop} (hq : MeasurableSet {w | q w}) :
    (∀ᵐ w ∂quartet S F, q w) ↔ ∀ᵐ x ∂S.law, ∀ e ∈ S.model.layout.event x,
      q (fun j ↦ unboxed S F x (S.model.layout.edge x e j)) :=
  S.model.ae_eventLaw_iff_all (unboxed_meas S F) hlift (unboxed_cov C) hq

theorem ae_unary_iff_all {q : Atom k → Prop} (hq : MeasurableSet {a | q a}) :
    (∀ᵐ a ∂unary S F p, q a) ↔ ∀ᵐ x ∂S.law, ∀ i ∈ S.model.layout.line x, q (unboxed S F x i) := by
  rw [unary, Measure.ae_sum_iff]
  have h (j : Fin 4) := S.model.ae_unbox_iff_all j (measurable_view S.model.layout p _ (S.frame F).rows_meas j) hlift (native_cov C j) continuous_forget.measurable (native_exact C j) hq
  constructor
  · intro ha
    filter_upwards [ae_all_iff.mpr (fun j ↦ (h j).mp (ha j))] with x hx i hi
    exact hx _ i hi rfl
  · intro hq j
    exact (h j).mpr (hq.mono fun x hx i hi _ ↦ hx i hi)

theorem hslot_native (j : Fin 4) : (quartet S F).map (fun w ↦ w j) ≪ (laneSpec S F p j).map forget :=
  S.model.eventSlot_ac_unbox j (unboxed_meas S F) _ hlift (native_cov C j) continuous_forget.measurable (native_exact C j)

theorem hslot : ∀ j, (quartet S F).map (fun w ↦ w j) ≪ unary S F p :=
  OrdinaryModel.slots_ac_total _ (hslot_native C hlift)

theorem hcover_native (hp : ∀ᵐ x ∂S.law, S.model.AllOnEvent x) (j : Fin 4) :
    (laneSpec S F p j).map forget ≪ (quartet S F).map (fun w ↦ w j) :=
  S.model.unbox_ac_eventSlot j (unboxed_meas S F) _ hlift (native_cov C j) (unboxed_cov C) hp
    continuous_forget.measurable (native_exact C j)

theorem hcover (hp : ∀ᵐ x ∂S.law, S.model.AllOnEvent x) :
    unary S F p ≪ Measure.sum (fun j : Fin 4 ↦ (quartet S F).map (fun w ↦ w j)) :=
  OrdinaryModel.total_ac_eventSlots _ (hcover_native C hlift hp)

theorem laneSpec_pos (j : Fin 4) : 0 < laneSpec S F p j univ :=
  S.model.slotSpectrum_pos_of_event j (unboxed_meas S F) _ hlift (native_cov C j)
    continuous_forget.measurable (native_exact C j)

end Erdos101.CalibratedLaw6
