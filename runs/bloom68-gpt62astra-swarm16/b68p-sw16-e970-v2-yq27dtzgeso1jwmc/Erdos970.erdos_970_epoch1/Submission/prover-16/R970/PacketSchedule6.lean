import Submission.R970.PacketHead6
import Submission.R970.MarkedInputs2
import Submission.R970.SignedGrid11

/-! The signed endpoint argument supplies actual clean packets on retained tags. -/
namespace Erdos970.ColumnJoin6
open Real Filter MarkedBox12

/-- The output dimension can depend on the Fourier cutoff. Neither the density
in an annulus nor any of the final column rates is paid at this step. -/
theorem schedule : Schedule := by
  intro J K A hA
  let s : ℕ := 2 * Grid4.scaleAxes K + 1
  let Cg : ℝ := 2*A + 2*(K:ℝ) + 1
  have hs : Grid4.scaleAxes K ≤ s := by dsimp [s]; omega
  have hCg : 2*A + 2*(K:ℝ) < Cg := by dsimp [Cg]; linarith
  refine ⟨s, ⟨Grid4.scaleAxes K,rfl⟩, Cg, ?_, ?_⟩
  · dsimp [Cg]; linarith only [hA, Nat.cast_nonneg (α:=ℝ) K]
  filter_upwards [SignedGrid11.eventually_clean s J K A Cg hs (by linarith) hCg] with H run
  intro B Q W S T dim c ht hL hQ hi term z src D eco sel inc
  exact run (by linarith) hi (c.inputs11 dim hL hQ ht term) z src D eco sel inc

end Erdos970.ColumnJoin6
