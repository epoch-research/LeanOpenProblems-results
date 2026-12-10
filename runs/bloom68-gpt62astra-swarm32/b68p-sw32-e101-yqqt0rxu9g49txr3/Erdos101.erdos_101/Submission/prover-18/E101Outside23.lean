import Submission.E101OverlaySynced23
import Submission.OutsidePair19

/-! On the original law, all positive-rank quotient maps see two strictly ordered
outside slopes on one and the same conull set. We may strictify the projective
symbol, if necessary, on that base without requiring chosen lifts to multiply. -/
namespace Erdos101.SyncTerminal
noncomputable section
open Function Filter Set NumberField MeasureTheory
open E101Minimal24 E101Kernel24 E101QuotChart24 E101Fiber24
open PackBridge PackModel Ordinary29
open scoped MatrixGroups E101Minimal24
variable {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] [AddAction Site X]
  {μ : Measure X} [IsProbabilityMeasure μ] {F : IntermediateField ℚ ℝ} {r d : ℕ}

/-- The hypothesis `hc` only concerns original connectedness. A simultaneous test
for every random flat requires no disintegration or measurable selection. -/
theorem outside_every_flat (O : OrdinaryModel lattice μ) (D : ChartClosure29.RayOverlay O F r)
    (hc : ∀ᵐ x ∂μ, ChartClosure29.Connected (O.layout.sample x)) (hd : 0 < d) :
    ∀ᵐ x ∂μ, ∀ W : Flat F (Fin r) d,
    ∃ i ∈ O.layout.line x, proj W (D.col x i) ≠ 0 ∧ ∃ j ∈ O.layout.line x, proj W (D.col x j) ≠ 0 ∧
      O.layout.m x i < O.layout.m x j := by
  have h := fullData_of_connected_overlay O D hc
  filter_upwards [h.spans,h.participates,h.rows] with x hs hp hr W
  have hn : proj W ≠ 0 := by
    obtain ⟨v,hv⟩ := proj_surjective W (fun _ ↦ 1)
    intro he
    have hh := congrFun hv (⟨0,hd⟩ : Fin d)
    simp [he] at hh
  exact E101OutsidePair19.exists_pair O _ hn hs hp hr

end
end Erdos101.SyncTerminal
