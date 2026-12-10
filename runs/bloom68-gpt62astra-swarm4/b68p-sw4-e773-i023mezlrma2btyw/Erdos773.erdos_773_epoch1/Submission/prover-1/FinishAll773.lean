import Submission.FinishLink773
import Submission.P773MatrixRich
import Submission.P773Finite

/-! # Discharging the literal atomic matrix input -/

namespace FinishLink773
open Filter ChirpDict773Consumer

/-- Matrix positivity on the fixed tail ultrafilter, for unrestricted varying finite lists. -/
theorem matrixInput : MatrixInput := by
  intro k hk hr
  exact P773MatrixAsym.pairList_pos (C := 4423680009216) (by decide) (@P773Finite.matrix)
    (Ultrafilter.of_le (atTop : Filter ℕ)) hk hr (m := PairList.m)
    PairList.a PairList.t PairList.h PairList.u PairList.l

/-- The square-Sidon maximum does not have the eventual near-linear lower bound. -/
theorem not_nearFull : ¬ Finish773.NearFull Finish773.m := not_nearFull_of_matrix matrixInput

end FinishLink773
