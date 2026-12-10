import Submission.R970.PacketSchedule6
import Submission.R970.ColumnPay6
import Submission.R970.PaidTransfer10
import Submission.GraphSmall1
import Submission.R970.ColumnRows12
import Submission.R970.FinalCore3

/-! The credited dyadic rows, prior to taking the Jacobsthal infimum.
This producer imports neither the specification nor either target theorem. -/
namespace Erdos970.ColumnJoin6

theorem paid_columns : Joint12.ColumnPayoff :=
  payoff_of_supply (GraphSupply.paidHead_of_small GraphSmall1.smallHead) schedule

theorem rows : ∃ c : ℝ, 0 < c ∧ Final3.Rows c := by
  obtain ⟨c,hc,many⟩ := Joint12.rootSupply_of_columnPayoff paid_columns
  refine ⟨c,hc,many.mono fun A allH => allH.mono fun H run a j lo hi => ?_⟩
  obtain ⟨good,_,row⟩ := run a j lo hi
  exact ⟨good,_,row⟩

end Erdos970.ColumnJoin6
