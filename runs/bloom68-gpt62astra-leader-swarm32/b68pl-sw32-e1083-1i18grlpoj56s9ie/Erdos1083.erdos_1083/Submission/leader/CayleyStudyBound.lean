import Submission.CayleyProjectedRank
import Submission.StudyPointBound

/-! # Signed Cayley point-rank bound for local three-dimensional motion packets -/
namespace Erdos1083.CayleyRank

theorem studyBound : StudyPointBound.Bounds (cost 3 4) := by
  intro sgn hs Z T a b D hd hm hr hc
  exact point (q := 4) (show 2 ≤ 3 by decide) 0 sgn hs T a b hd le_rfl hm hr hc

end Erdos1083.CayleyRank
