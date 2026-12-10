import Submission.LastMile26
import Submission.QOrder5
import Submission.WCap7
import Submission.ConditionalQuot21

/-! # The contradiction at an order between two consecutive dyadic squares -/
namespace Erdos713

theorem not_universal_power_law : ¬ Endpoint.UniversalLaw := by
  apply Endpoint.not_universal_of_rules quotient_order5
  intro ξ η K hξ hξ₁ hη hK m hm hm3 ht N₀
  exact ConditionalQuot21.eventual_quotient hξ hξ₁ hη hm ht N₀
    (WCap7.eventually_residual hm3 hK 1 zero_lt_one) (WCap7.eventually_tail hm3 hK)

end Erdos713
