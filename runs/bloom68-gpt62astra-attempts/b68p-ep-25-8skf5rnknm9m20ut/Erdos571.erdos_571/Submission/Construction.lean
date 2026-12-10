import Submission.CTRational
import Submission.CTAsymptotic

/-! The capped-subdivision transfer implies the rational Turán exponent
conjecture on `[1,2)`. No uncolored-to-colored conversion for disconnected
patterns is assumed: both estimates are part of the template induction. -/
namespace E571

theorem conclusion (ht : Transfer) : ∀ α : ℚ, 1 ≤ α → α < 2 →
    ∃ q : ℕ, ∃ G : SimpleGraph (Fin q), G.IsBipartite ∧ Asymptotics.IsTheta Filter.atTop
      (fun n : ℕ => (SimpleGraph.extremalNumber n G : ℝ)) (fun n : ℕ => (n : ℝ) ^ (α : ℝ)) := by
  intro α h₁ h₂
  obtain ⟨T,ha,he,hr,hu⟩ := CT.rational ht (α-1) (by linarith) (by linarith)
  have hexp : 1 + ((α-1 : ℚ):ℝ) = (α:ℝ) := by push_cast; ring
  simpa only [hexp] using T.attain ha he hr hu

end E571
