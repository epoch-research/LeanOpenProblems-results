import Submission.PureCubePriceChecks0
import Submission.PureCubePriceChecks1
import Submission.PureCubePriceChecks2
import Submission.PureCubePriceChecks3

/-! Soundness of all prices available to the diagonal checker. -/
namespace Erdos1020.Blocks.Cube.Pure
open Mixed
set_option maxRecDepth 32768
set_option maxHeartbeats 40000000
set_option Elab.async false
theorem prices_ok : Meets prices := by
  intro j hj k hk
  change j < 2573 at hj
  have h : quoteOK j := by
    by_cases h0 : j < 672
    · exact quotePart0 (by omega) h0
    by_cases h1 : j < 1344
    · exact quotePart1 (by omega) h1
    by_cases h2 : j < 2016
    · exact quotePart2 (by omega) h2
    exact quotePart3 (by omega) hj
  exact of_decide_eq_true (of_allN h hk)
end Erdos1020.Blocks.Cube.Pure
