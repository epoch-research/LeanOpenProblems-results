import Submission.Local3Coeff0
import Submission.Local3Coeff1
import Submission.Local3Coeff2
import Submission.Local3Coeff3
import Submission.Local3Coeff4
import Submission.Local3Coeff5

/-! # Local pair/triple inequality for three blocks and the two-vertex hole -/

namespace Erdos1020.Local3

theorem weighted {L R : Finset Edge} (h : Admissible L R) (s : ℕ) (hs : 3 ≤ s) : Goal L R s := by
  apply goal_of_coeff h _ s hs
  intro j
  fin_cases j
  · exact Coeff0.inequality h
  · exact Coeff1.inequality h
  · exact Coeff2.inequality h
  · exact Coeff3.inequality h
  · exact Coeff4.inequality h
  · exact Coeff5.inequality h

end Erdos1020.Local3
