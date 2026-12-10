import Submission.StaticSeedStart
import Submission.SampleCandidate
import Submission.CandidateModels
import Submission.GroundNoGo
import Submission.PairFramePower
import Submission.QuarticSparse

namespace Erdos104.StaticFront

/-- The static quota for real unit-circle configurations, with the cutoff chosen before the tile. -/
theorem staticQuota : AdditiveStatic.StaticQuota ℝ := by
  by_contra fail
  obtain ⟨P, ⟨S⟩⟩ := StaticSeedInput.neg_start fail
  exact noGround PairFrame.law.{0,0} (QuarticRows.sparse.{0} 8) P
    (CandidateGround.models PairFrame.law.{0,0} P S S.candidate)

end Erdos104.StaticFront
