import Submission.UpperAlmost
import Submission.UpperReduce

namespace E571

/-- Upper transference for the two-anchor operation. `k` is the number of
intermediate vertices on each replaced edge. -/
theorem anchor_upper (F : Frame) (k : ℕ) (b : ℝ) (hb : 0 ≤ b) (hb' : b < 1)
    (hR : F.Rigid) (hU : F.Upper b) : ∃ C : ℝ, 0 < C ∧ ∀ {W : Type} [Fintype W]
      (G : SimpleGraph W) [DecidableRel G.Adj], ¬ F.Anchored k G →
      (G.edgeFinset.card : ℝ) ≤ C * (Fintype.card W : ℝ) ^ (1+(1/((k:ℝ)+2-b))) :=
  UpperProof.from_almost F k _ (one_div_pos.mpr (by linarith [Nat.cast_nonneg (α:=ℝ) k]))
    (UpperProof.almost_degree F k b hb hb' hR hU)
end E571
