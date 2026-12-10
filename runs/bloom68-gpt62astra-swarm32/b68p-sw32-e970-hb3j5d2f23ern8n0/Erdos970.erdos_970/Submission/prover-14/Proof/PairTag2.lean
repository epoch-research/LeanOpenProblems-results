import Submission.Proof.PairGeometry2
import Submission.Proof.Work32.MarkerScale

/-! # Prefix room on the occupied two-marker dyads -/
namespace PairGeometry2
open MarkerBox32 Real

/-- All physical two-marker geometric hypotheses for one occupied tag. -/
theorem tag_prefix {X H : ℝ} {p q : ℕ} (hX : 0<X) (hL : 100≤log X) (hH : 1≤H)
    (hp : p.Prime) (hq : q.Prime) (tp : TopBand X p) (tq : LowBand X q) :
    [p,q] ∈ (root X).paths ∧ q ≤ cutoff (tag p q) ∧ cutoff (tag p q) ≤ p ∧
      (cutoff (tag p q):ℝ)^2 ≤ level X H (tag p q) := by
  obtain ⟨pLo,-⟩ := edge_bracket hp.ne_zero
  obtain ⟨qLo,qHi⟩ := edge_bracket hq.ne_zero
  have h := prefix_bounds hX hL hH hp hq (edge_pos _) (edge_pos _)
    (by rw [show (39/100:ℝ) = 0.39 by norm_num]; exact tp.1) (by rw [show (40/100:ℝ) = 0.40 by norm_num]; exact tp.2.le)
    (by rw [show (16/100:ℝ) = 0.16 by norm_num]; exact tq.2.le) pLo qLo qHi.le
  simpa only [cutoff,tag,level,mul_assoc] using h

end PairGeometry2
