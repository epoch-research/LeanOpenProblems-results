import Submission.PNMellin
import Submission.PNRamp
import Submission.PNReg
import Submission.PNZero
import Submission.PNSum

/-! The two estimates needed to compute the unsifted masses and to average over primes. -/

namespace E970
open PN

theorem sw_lio : SW ∧ Lio := summatory (ramp_bound mellin_formula abs_bound)
  (zero_bound reg_bound) reg_bound

theorem sw : SW := sw_lio.left
theorem lio : Lio := sw_lio.right

end E970
