import Submission.E101.Bridge.DirectionSelection
import Submission.E101.Bridge.DirectionLab

/-! # Pull the original camera through a cut and the final finite mask -/
namespace E101.Bridge.Direction
open Camera Camera.Breadth Process Stationary MeasureTheory Periods
open scoped Classical
noncomputable section
variable {Ω : Type} [MeasurableSpace Ω] [AddAction Cell Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {gap : ℝ} {X : Ω → Code}
variable {k : Subfield ℝ} [Countable k] {m r : ℕ}

/-- This is `L.view (B.π z)`, also when `B` was obtained by composing cuts.
`B.Y` is only a.e. a mask; use `B.sub` rather than a pointwise factor law. -/
theorem cut_reads (L : Law k μ gap X m) (B : Cut μ gap X) : ∀ᵐ z ∂B.law, ∀ b : Keep.Bits,
    Reads ((B.Y z).mask b) ((B.model (ofChart L)).q z) (L.view (B.π z)).camera := by
  filter_upwards [B.projection.quasiMeasurePreserving.tendsto_ae L.geometry,B.sub] with z geom ⟨c,eqn⟩ b
  rw [eqn]; exact ((reads_of_geometry geom).mask c).mask b

/-- Physical `Tables`, using the actual original camera at the selected
cut sample. Forgetting the extra conjunct gives `Breadth.Tables`. -/
abbrev PhysicalTables (L : Law k μ gap X m) (B : Cut μ gap X) (r : ℕ) := TablesWith (B.model (ofChart L)) r
  (fun z b => Reads ((B.Y z).mask b) ((B.model (ofChart L)).q z) (L.view (B.π z)).camera)

theorem physical_tables (L : Law k μ gap X m) (B : Cut μ gap X) (hg : 0 < gap) (H : Hyper (B.model (ofChart L)) r) :
    PhysicalTables L B r := hyper_tables_with hg H _ (cut_reads L B)

end
end E101.Bridge.Direction
