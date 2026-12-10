import Submission.Repair
import Submission.Compression

/-! A uniform finite obstruction bound, combining localized cut repair and radius compression. -/

namespace Erdos74Proof
universe u

/-- This finite bound need not be sharp: its inverse gives the counterexample function. -/
def witnessBound (t : ℕ) : ℕ := compressionBound (radiusBound t) t

theorem boundedWitness_property : BoundedWitnessProperty.{u} witnessBound := by
  intro W hW G hG
  obtain ⟨S, hS, ht⟩ := not_three_radius G hG
  obtain ⟨J, T, hJ, hT, hsupport, hcost, hcard⟩ :=
    compress_radius G S (radiusBound (tau (restrict G S))) hS
  refine ⟨J, T, hJ.trans (restrict_le G S), hT, hsupport, ?_, ?_⟩
  · simpa only [hcost] using ht
  · simpa only [witnessBound, hcost] using hcard

end Erdos74Proof
