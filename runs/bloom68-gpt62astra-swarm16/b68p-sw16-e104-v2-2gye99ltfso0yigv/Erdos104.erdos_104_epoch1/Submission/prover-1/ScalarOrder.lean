import Submission.ThreeOrderLaw
import Submission.ScalarComponentBound
namespace Erdos104.ThreePort
theorem actualOrder (d : ℕ) : OrderLaw d (ScalarRows.C d) := by
  intro Q H hnz hD E a b c n J ha hb hc hab hac eqn dense
  exact ScalarRows.dense_or_small_unconditional H hnz hD E a b c ha hb hc hab hac eqn dense
end Erdos104.ThreePort
