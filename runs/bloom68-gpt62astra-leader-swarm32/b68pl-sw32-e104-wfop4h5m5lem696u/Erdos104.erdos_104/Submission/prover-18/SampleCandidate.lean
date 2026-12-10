import Submission.SampleFirstCase
import Submission.StaticCatalog

/-! # The finite-row catalog of a retained sample -/

namespace Erdos104.StaticSeedInput.Sample

open scoped Erdos104.StaticFront Erdos104.SplitGerms Erdos104.RaggedScalars

/-- The catalog occurs on positive-density subsets of arbitrarily large rows of the sample,
with density measured against the original row width. -/
theorem candidate {P : StaticFront.Sequence} (S : Sample P) :
    StaticCatalog.Candidate (StaticSeedInput.Scale P) (fun m ↦ (S.A m).1)
      (fun n ↦ MarkRows.slot (S.sel.H n) (P.row n).b)
      (fun n ↦ MarkRows.slot (S.sel.H n) (P.row n).c)
      (fun i ↦ (S.B i).1) (fun i ↦ (S.C i).1) (fun m ↦ (S.Q m).1)
      SplitGerms.kPlane.sigma SplitGerms.LPlane.sigma :=
  StaticCatalog.candidate S.lim.returns _ _ _ _ _ _ _ _ S.firstCase

end Erdos104.StaticSeedInput.Sample
