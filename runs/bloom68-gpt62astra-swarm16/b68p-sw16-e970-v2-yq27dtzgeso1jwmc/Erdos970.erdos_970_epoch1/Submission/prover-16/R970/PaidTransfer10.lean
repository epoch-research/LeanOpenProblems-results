import Submission.R970.SignedCert10
import Submission.R970.PaidHead10

/-! # The actual annular estimates imply the light two-branch payoff header. -/
namespace Erdos970.GraphSupply

theorem paidHead_of_small (hs : SmallRows) : PaidHead10.Supply := by
  obtain ⟨rates,J,allA⟩ := paid_of_small hs
  refine ⟨rates,J, fun A ha => ?_⟩
  obtain ⟨K,_,hk,run⟩ := allA A ha
  exact ⟨K,hk,run⟩

end Erdos970.GraphSupply
