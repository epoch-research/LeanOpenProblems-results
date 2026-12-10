import Submission.StageBCollate10
import Submission.VerticalC11
import Submission.StageCBundle26
import Submission.ChartVertical15
import Submission.BinaryEndgame2

/-! # Binary-plane midpoint contradiction for Erdős problem 713 -/
open Filter SimpleGraph
open scoped Classical
namespace Erdos713

theorem no_universal_law : ¬ BinaryEndgame.AllFiniteLaw :=
  BinaryEndgame.disproof_from_interfaces BinaryStage.H
    (fun b _ G ↦ BookCount.BookFree G (2*b+10000))
    (fun _ Q ↦ Chart28.BaseLinear Q ∧ Chart28.AvoidNF Q)
    (.of_forall fun b ↦ ⟨BinaryStage.bip b, BinaryStage.nondeg b, BinaryStage.binaryLower b⟩)
    VerticalB.stageB
    (QuotientPost.stageC_of_clusters 10000 (fun e he _ ↦ by
      simpa only [mul_assoc, mul_comm (Real.sqrt _) (↑_ : ℝ)] using BookStability.book_quotient 10000 he))
    (ChartStability.macro_stability (1/10) (by norm_num))

end Erdos713
