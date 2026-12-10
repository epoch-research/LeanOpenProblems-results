import Submission.E101Synchronized23
import Submission.E101OverlayUse23

/-! Literal post-synchronization terminal on the `RayOverlay`. Its last assumption
is the existential projective frame and outside-place similarity for the displayed
quotient change. No choice for that frame is made before the upper law is chosen. -/
namespace Erdos101.SyncTerminal
open Function Set NumberField MeasureTheory Matrix.ProjGenLinGroup
open E101Minimal24 E101Kernel24 E101QuotChart24 E101Fiber24 E101Gauge24
open GaugeTransport PackBridge PackModel Ordinary29
open scoped MatrixGroups E101Minimal24
noncomputable section
variable {X Y : Type*} [MeasurableSpace X] [StandardBorelSpace X] [AddAction Site X]
    [MeasurableSpace Y] [StandardBorelSpace Y] [AddAction Site Y]
    {μ : Measure X} [IsProbabilityMeasure μ] {η : Measure Y} [IsProbabilityMeasure η]
    {F : IntermediateField ℚ ℝ} [NumberField F] [Countable F] {r d : ℕ}

/-- The move is AE in the original base; the selected quotient and synchronized
frame live on the ergodic extension. The terminal does not require ergodicity of
any additional extension. -/
theorem no_overlay_sync (O : OrdinaryModel lattice μ) (D : ChartClosure29.RayOverlay O F r)
    (hc : ∀ᵐ x ∂μ, ChartClosure29.Connected (O.layout.sample x)) (hd : 0 < d)
    (N : OrdinaryModel lattice η) (loc : Y → X × Flat F (Fin r) d)
    (hN : NoFlat T D.move μ d) (hl : Measurable loc) (hμ : η.map (fun y ↦ (loc y).1) = μ)
    (hpos : ∀ g : Site, (fun y ↦ loc (g +ᵥ y)) =ᵐ[η] qStep T D.move d g ∘ loc)
    (hchart : ∃ f : Y → PGL(d,F), Measurable f ∧ ∃ S : Finset (FinitePlace F), ∀ g : Site,
      ∀ᵐ y ∂η, ∃ M : GL (Fin d) F, mk M = f (g +ᵥ y) * quotientChange D.move g (loc y) * (f y)⁻¹ ∧
        ∀ p ∉ S, ∃ c : ℝ, ∀ z, placeSup p (linear M z) = c * placeSup p z) : False := by
  obtain ⟨f,hf,S,hS⟩ := hchart
  let ν : ProbabilityMeasure Y := ⟨η,inferInstance⟩
  exact no_synchronized O (fullData_of_connected_overlay O D hc) hd ν T loc f hN
    (fun g ↦ measurable_to_countable' (D.hmove g)) N.preserving hl hμ hpos hf
    (ae_of_all _ fun y ↦ zero_vadd _ y) (fun g h ↦ ae_of_all _ fun y ↦ (add_vadd g h y).symm) D.mul
    (P₀ := S) hS

end
end Erdos101.SyncTerminal
