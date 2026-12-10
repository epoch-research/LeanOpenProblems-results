import Submission.E101Selected23
import Submission.DirectFixed21

/-! A connected ordinary positive lattice diagram has no transported capped
number-field ray overlay. The synchronized frame and its selected base/quotient
are both outputs of the actual ordinary data. -/
namespace Erdos101.SyncTerminal
noncomputable section
open MeasureTheory Set Ordinary29 NumberField E101OrdinaryDust21 E101PhysicalChart21
open scoped E101Minimal24 MatrixGroups

/-- The entire arithmetic obstruction, from the selected field-valued full diagram.
No chart, cuts, norm bounds, or conditional irreducibility assumed. -/
theorem no_overlay {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] [AddAction Site X]
    {μ : Measure X} [IsProbabilityMeasure μ] [ErgodicVAdd Site X μ]
    (O : OrdinaryModel lattice μ) {F : IntermediateField ℚ ℝ} [NumberField F] {r : ℕ}
    (D : ChartClosure29.RayOverlay O F r) (hc : ∀ᵐ x ∂μ, ChartClosure29.Connected (O.layout.sample x)) : False := by
  let : Countable F := E101Fiber24.countable_numberField F
  let : MeasurableSpace F := ⊤
  let : MeasurableSingletonClass F := ⟨fun _ ↦ trivial⟩
  obtain ⟨s⟩ := exists_selected O D hc
  apply s.false_of_frame hc
  apply fixed_atLoc_ae s.N O D.move D.col s.C.loc (fun g => measurable_to_countable' (D.hmove g)) D.mul
    (fun i => measurable_to_countable' (D.hcol i)) _ s.hd s.hN s.C.loc_measurable s.C.projects
    s.loc_cov s.hR s.hInc s.hPerm s.outside
  filter_upwards [ae_all_iff.mpr D.carries] with x hx g i hi
  obtain ⟨M,he,h⟩ := hx g
  obtain ⟨u,hu⟩ := h i hi
  exact ⟨M,he,u,u.ne_zero,hu⟩

end
end Erdos101.SyncTerminal
