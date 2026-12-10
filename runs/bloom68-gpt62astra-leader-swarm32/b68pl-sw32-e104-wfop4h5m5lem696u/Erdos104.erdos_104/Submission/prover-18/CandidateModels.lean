import Submission.CandidateGround
import Submission.GroundModel

/-! Recurrent authentic ground models from the observed catalog. -/
namespace Erdos104.CandidateGround
open StaticFront StaticSeedInput Filter

theorem models (cap : ∀ m, ∃ N, PairFrame.Law.{0,0} m N) (P : Sequence) (S : Sample P)
    (h : Catalog S) : ∃ m J : ℕ, ∃ᶠ n in atTop, ∃W : Finset (P.row n).E,
      (P.row n).width^2 ≤ J*W.card ∧ Nonempty (GroundModel (P.row n) W m) := by
  obtain ⟨D,J,freq⟩ := frequent cap P S h
  refine ⟨6*D+4,J,freq.mono ?_⟩
  rintro n ⟨W,hw,s,hg,hl⟩
  exact ⟨W,hw,GroundModel.of_witness (R:=P.row n) s hg hl⟩

end Erdos104.CandidateGround
