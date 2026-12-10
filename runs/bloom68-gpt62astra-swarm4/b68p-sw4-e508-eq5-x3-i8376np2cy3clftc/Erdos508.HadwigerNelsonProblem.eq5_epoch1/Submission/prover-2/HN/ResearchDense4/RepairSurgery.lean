import Submission.HN.ResearchDense4.RepairPass
import Submission.HN.ResearchDense4.RepairGuard

/-! Elimination of fourfolds and then triples by two entire-chart surgeries. -/
namespace HN4
namespace Chart

/-- Repaint a chart of multiplicity at most four (the bound holds for every
chart by the angular theorem), returning the new chart with its certificate. -/
noncomputable def fourToThree (C : Chart) (N : NeighborhoodInput) (R : FourfoldInput) :
    {D : Chart // ∀ x, (D.L x).card ≤ 3} :=
  let h := C.simultaneous_pass N C.surgeryGuard (n := 3) (by decide) (C.four_anchor R C.surgeryGuard)
  ⟨h.choose,h.choose_spec⟩

/-- Repaint the triples of the *new* chart; no fourfold input is used here. -/
noncomputable def threeToTwo (C : Chart) (N : NeighborhoodInput) (cap : ∀ x, (C.L x).card ≤ 3) :
    {D : Chart // ∀ x, (D.L x).card ≤ 2} :=
  let h := C.simultaneous_pass N C.surgeryGuard (n := 2) le_rfl (C.three_anchor C.surgeryGuard cap)
  ⟨h.choose,h.choose_spec⟩

end Chart

/-- Apart from the checked chart geometry, the only inputs are the disjoint
neighborhood theorem and local repairability of non-safe fourfolds. -/
theorem no_chart_of_surgery (N : NeighborhoodInput) (R : Chart.FourfoldInput) : ¬ Nonempty Chart := by
  rintro ⟨C⟩
  let D := C.fourToThree N R
  let E := D.val.threeToTwo N D.property
  exact E.val.not_forall_card_le_two E.property

end HN4
