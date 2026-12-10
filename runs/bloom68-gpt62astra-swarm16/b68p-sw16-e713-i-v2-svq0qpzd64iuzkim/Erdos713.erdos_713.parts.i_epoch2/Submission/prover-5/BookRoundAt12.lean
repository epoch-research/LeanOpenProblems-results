import Submission.BookBallStability12
import Submission.RoundAt12
import Submission.MarkEnd7
import Submission.PackFree9

/-! The `RoundAt` input to the marked-graph endgame, for actual book-free hosts. -/

namespace Erdos713.Mark
open Filter

/-- Book stability and the book-copy conversion give the full rounding certificate. -/
theorem book_roundAt : ∀ γ : ℝ, 0 < γ → γ < 1 → ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧
    ∀ᶠ d : ℕ in atTop, ∀ᶠ m : ℕ in atTop,
      RoundAt (fun d _ G ↦ Book713.IsBookFree G (2*d+3)) γ ε d m :=
  roundAt_of_ballStability Cluster.book_ball_stability (fun _ _ _ h ↦ Book713.IsBookFree.D_free h)

end Erdos713.Mark
