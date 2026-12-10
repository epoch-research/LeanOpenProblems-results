import Submission.SplitApexBadLibrary
import Submission.SplitApexUpperTransfer
import Submission.ExponentOne

/-!
# Rational Turán exponents via split-apex subdivisions

The finite common-prefix theorem supplies the same-envelope bad-path library.
The clean open-path argument turns it into the sharp split-apex upper transfer.
The balanced rooted construction and terminating rational descent then combine
these uppers with the proved algebraic lower bound for the same fixed graph.
The endpoint exponent one is supplied by the three-vertex path.
-/

namespace Erdos571
open SimpleGraph Filter

/-- The unconditional sharp upper transfer for the literal split-apex operation. -/
theorem split_apex_upper_transfer : SplitApex.EnvelopeUpperTransfer :=
  SplitApex.envelope_upper_transfer SplitApex.envelope_bad_path_library

/-- Every rational exponent strictly between one and two has a fixed finite
bipartite witness, with matching upper and lower extremal bounds. -/
theorem rational_turan_exponent_pos (α : ℚ) (hα : 1 < α) (hα2 : α < 2) :
    ∃ q : ℕ, ∃ G : SimpleGraph (Fin q), G.IsBipartite ∧
      Asymptotics.IsTheta atTop
        (fun n : ℕ => (extremalNumber n G : ℝ))
        (fun n : ℕ => (n : ℝ) ^ (α : ℝ)) := by
  have h := SplitApex.conditional_single_graph split_apex_upper_transfer
    (α - 1) (by linarith) (by linarith)
  have he : (1 : ℝ) + ((α - 1 : ℚ) : ℝ) = (α : ℝ) := by
    push_cast
    ring
  simpa only [he] using h

/-- Rational Turán exponent theorem, including the linear endpoint. -/
theorem rational_turan_exponent :
    ∀ α : ℚ, 1 ≤ α → α < 2 →
      ∃ q : ℕ, ∃ G : SimpleGraph (Fin q), G.IsBipartite ∧
        Asymptotics.IsTheta atTop
          (fun n : ℕ => (extremalNumber n G : ℝ))
          (fun n : ℕ => (n : ℝ) ^ (α : ℝ)) := by
  intro α hα hα2
  rcases eq_or_lt_of_le hα with h | h
  · subst α
    simpa only [Rat.cast_one] using exponent_one
  · exact rational_turan_exponent_pos α h hα2

end Erdos571
