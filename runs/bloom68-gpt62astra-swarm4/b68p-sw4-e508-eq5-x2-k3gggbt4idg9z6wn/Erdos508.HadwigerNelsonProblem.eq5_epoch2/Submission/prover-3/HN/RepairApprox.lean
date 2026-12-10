import Submission.HN.Repair
import Submission.HN.Approx

/-! # Optional bridge from the existing approximation module

This file is not needed by the standalone fractional repair theorem in `HN.Repair`.
-/

namespace HN.Repair
open Set MeasureTheory

/-- The fractional limits constructed by `HN.Approx` satisfy the repair interface. -/
theorem exists_repaired_of_fractional {w : Ink → Plane → ℝ} (hw : Approx.Fractional w) :
    ∃ c : Plane → Ink, Repaired w c := by
  have hb (i : Ink) : ∀ᵐ x ∂volume, w i x ∈ Icc 0 1 := .of_forall (hw.bounds i)
  exact exists_repaired hw.measurable hb hw.simplex (component_zero_of_sum_zero hw.measurable hb hw.zero_defect)

/-- Approximate measurable witnesses on expanding disks yield a pointwise proper
five-coloring of the entire plane, measurable for the completion of area. -/
theorem exists_proper_coloring_of_approximate (h : Approx.ApproximateColorings) :
    ∃ c : Plane → Ink, (∀ x y, dist x y = 1 → c x ≠ c y) ∧
      ∀ i, NullMeasurableSet (c ⁻¹' {i}) volume := by
  obtain ⟨w, hm, hb, hs, hz⟩ := Approx.exists_fractional h
  exact exists_proper_coloring_of_sum_zero hm (fun i ↦ .of_forall (hb i)) hs hz

end HN.Repair
