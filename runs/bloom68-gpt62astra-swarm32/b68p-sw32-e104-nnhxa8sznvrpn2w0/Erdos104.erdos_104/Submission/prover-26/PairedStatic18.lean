import Submission.PairedStagesSampler18
import Submission.PairedSampleLine22

/-! # A two-role support inverse, three bounded-degree supports, and one common line
suffice for the paired unit-circle sparsity estimate. -/

namespace Erdos104.PairedStages
open Filter SupportBootstrap PairedTransfer

theorem Stages.force (X : Stages) (three : ThreeEstimate) : X.LineMass := by
  obtain ⟨T,hw,ab,ah,bh⟩ := X.sampleMarks
  exact PairedSample.physical_same_line_mass three (X.grow.mono_left Nat.hyperfilter_le_atTop) T X.m
    ab ah bh (.of_forall fun _ => Finset.Subset.rfl) (.of_forall X.budget) (.of_forall X.proper)
    (.of_forall X.moved) (.of_forall X.opp) X.F (.of_forall X.good)
    (hw.mono fun j hj => X.vanish j.1 j.2 hj)

/-- Only the three separately proved uniform estimates enter this conclusion: there
are no further requirements on densities, generic samplers, directions, or field ranks. -/
theorem paired_of_inputs (first : TwinInverse) (three : ThreeEstimate) (lineBound : SameLineBound) :
    PairedCleanEstimate := clean_of_lineMass first lineBound (fun X => X.force three)

end Erdos104.PairedStages
