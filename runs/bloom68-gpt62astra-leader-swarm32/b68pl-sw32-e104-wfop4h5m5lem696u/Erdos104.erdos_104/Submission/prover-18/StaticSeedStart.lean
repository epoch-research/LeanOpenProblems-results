import Submission.StaticFrontStart
import Submission.StaticSeedInput

/-! Failure of the real static quota gives a sequence with a sample on that same sequence. -/

namespace Erdos104.StaticSeedInput

theorem neg_start (h : ¬ AdditiveStatic.StaticQuota ℝ) :
    ∃ P : StaticFront.Sequence, Nonempty (Sample P) := by
  obtain ⟨P⟩ := StaticFront.start h
  exact ⟨P, sample P⟩

end Erdos104.StaticSeedInput
