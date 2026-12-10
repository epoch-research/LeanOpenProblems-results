import Submission.BookRound10

/-! The ball certificate from `NearBook`, in the namespace of the cluster rounding API. -/

namespace Erdos713.Cluster

/-- Ball stability for ordinary book-free hosts, obtained from `MarkStab.near_book_raw`. -/
theorem book_ball_stability : BallStability (fun d _ G ↦ Book713.IsBookFree G (2*d+3)) :=
  BookRound10.ballStability

end Erdos713.Cluster
