import Submission.HN.HN13PerErr
import Submission.HN.HN12.NoFullGerm
import Submission.HN11.TraceFinish

/-! Construction of the binary rim from a single measurable proper coloring of the plane. -/
noncomputable section
namespace HNMeasurableRim
open Metric Set MeasureTheory Function Filter
open scoped Topology

/-- Upper-level assembly for the measurable obstruction, with normalized Borel Haar angle. -/
theorem exists_binary [MeasurableSpace Circle] [BorelSpace Circle] (μ : Measure Circle)
    [μ.IsHaarMeasure] [IsProbabilityMeasure μ] {c : ℂ → Fin 5} (hc : AEMeasurable c volume)
    (hp : ∀ x y, ‖x-y‖=1 → c x ≠ c y) :
    ∃ (hue : Bool → Fin 5), Injective hue ∧ ∃ x ∈ HNMesh.Q, ∃ g b, R16Mask.BinaryRim μ g c hue x b := by
  let δ := fun n : ℕ => 1 / ((n:ℝ)+1)
  have hd (n : ℕ) : 0 < δ n := by dsimp [δ]; positivity
  let D (n : ℕ) := Classical.choice (HN13PerErr.exists_admissible hc hp (hd n))
  exact HN11.binary_of_traces μ hc hp (show IsCompact HNMesh.Q from isCompact_closedBall ..)
    (fun n => (D n).x_in) (fun n => (D n).trace) (fun n => (D n).cyclic)
    tendsto_one_div_add_atTop_nhds_zero_nat (fun n => (D n).incident)
    (fun x _ => HNNoFullGerm.exists_null_hue_ball hc hp x) (fun n => (D n).measurable.aemeasurable)
    (fun n => (D n).periodic) (fun n => (D n).turn) (fun n => (D n).avoids)

end HNMeasurableRim
