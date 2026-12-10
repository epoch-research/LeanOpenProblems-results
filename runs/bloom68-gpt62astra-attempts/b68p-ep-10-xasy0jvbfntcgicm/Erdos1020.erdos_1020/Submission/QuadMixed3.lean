import Submission.QuadMixedCheck0
import Submission.QuadMixedCheck1
import Submission.QuadMixedCheck2
import Submission.QuadMixedCheck3
import Submission.QuadMixedCheck4
import Submission.QuadMixedCheck5
import Submission.QuadMixedCheck6
import Submission.QuadMixedCheck7

/-! The two mixed three-block rows, proved using the common family-decision
forest and certified block prices. No packet order or maximizing family is assumed. -/
namespace Erdos1020.Blocks.Mixed

theorem all_boxes (i : ℕ) (h : i < 751) : BoxOK book15 (box3 i) := by
  apply box_of_test
  by_cases hi0 : i < 96
  · exact sheet0 i (by omega) hi0
  by_cases hi1 : i < 192
  · exact sheet1 i (by omega) hi1
  by_cases hi2 : i < 288
  · exact sheet2 i (by omega) hi2
  by_cases hi3 : i < 384
  · exact sheet3 i (by omega) hi3
  by_cases hi4 : i < 480
  · exact sheet4 i (by omega) hi4
  by_cases hi5 : i < 576
  · exact sheet5 i (by omega) hi5
  by_cases hi6 : i < 672
  · exact sheet6 i (by omega) hi6
  exact sheet7 i (by omega) h

theorem bound3 (L C B : Shift.Family 15) (W : Finset (Fin 15)) (hl : Layers 4 3 L C) (hp : Packets 4 3 L C B W) : Target 3 L C B :=
  reduce3 all_boxes L C B W hl hp

end Erdos1020.Blocks.Mixed

namespace Erdos1020.Blocks

theorem row4_3_27 : Row 4 3 (50*162-27*153) (27*37) (50*37) :=
  fun L C B W hl hp => (Mixed.bound3 L C B W hl hp).1

theorem row4_3_28 : Row 4 3 (50*162-28*153) (28*37) (50*37) :=
  fun L C B W hl hp => (Mixed.bound3 L C B W hl hp).2

end Erdos1020.Blocks
