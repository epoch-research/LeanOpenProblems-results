import Submission.Bound3.Blocks.B400
import Submission.Bound3.Blocks.B401
import Submission.Bound3.Blocks.B402
import Submission.Bound3.Blocks.B403
import Submission.Bound3.Blocks.B404
import Submission.Bound3.Blocks.B405
import Submission.Bound3.Blocks.B406
import Submission.Bound3.Blocks.B407
import Submission.Bound3.Blocks.B408
import Submission.Bound3.Blocks.B409
import Submission.Bound3.Blocks.B410
import Submission.Bound3.Blocks.B411
import Submission.Bound3.Blocks.B412
import Submission.Bound3.Blocks.B413
import Submission.Bound3.Blocks.B414
import Submission.Bound3.Blocks.B415

/-! Logical assembly of checked blocks 400 through 415. -/
namespace Bound3.Group025
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem excluded (k : ℕ) (hlo : 26242151 ≤ k) (hhi : k < 27290727)
    (hp : SixPrimes k) (hg : Erdos647Bound.Good24 (Erdos647Bound.M * k)) : False := by
  by_cases h408 : k < 26766439
  ·
    by_cases h404 : k < 26504295
    ·
      by_cases h402 : k < 26373223
      ·
        by_cases h401 : k < 26307687
        ·
          exact block_sound 26242151 65536 rules Block400.entries rules_valid Block400.bitmap Block400.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 26307687 65536 rules Block401.entries rules_valid Block401.bitmap Block401.checked k (by omega) (by omega) (by omega) hp hg
      ·
        by_cases h403 : k < 26438759
        ·
          exact block_sound 26373223 65536 rules Block402.entries rules_valid Block402.bitmap Block402.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 26438759 65536 rules Block403.entries rules_valid Block403.bitmap Block403.checked k (by omega) (by omega) (by omega) hp hg
    ·
      by_cases h406 : k < 26635367
      ·
        by_cases h405 : k < 26569831
        ·
          exact block_sound 26504295 65536 rules Block404.entries rules_valid Block404.bitmap Block404.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 26569831 65536 rules Block405.entries rules_valid Block405.bitmap Block405.checked k (by omega) (by omega) (by omega) hp hg
      ·
        by_cases h407 : k < 26700903
        ·
          exact block_sound 26635367 65536 rules Block406.entries rules_valid Block406.bitmap Block406.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 26700903 65536 rules Block407.entries rules_valid Block407.bitmap Block407.checked k (by omega) (by omega) (by omega) hp hg
  ·
    by_cases h412 : k < 27028583
    ·
      by_cases h410 : k < 26897511
      ·
        by_cases h409 : k < 26831975
        ·
          exact block_sound 26766439 65536 rules Block408.entries rules_valid Block408.bitmap Block408.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 26831975 65536 rules Block409.entries rules_valid Block409.bitmap Block409.checked k (by omega) (by omega) (by omega) hp hg
      ·
        by_cases h411 : k < 26963047
        ·
          exact block_sound 26897511 65536 rules Block410.entries rules_valid Block410.bitmap Block410.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 26963047 65536 rules Block411.entries rules_valid Block411.bitmap Block411.checked k (by omega) (by omega) (by omega) hp hg
    ·
      by_cases h414 : k < 27159655
      ·
        by_cases h413 : k < 27094119
        ·
          exact block_sound 27028583 65536 rules Block412.entries rules_valid Block412.bitmap Block412.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 27094119 65536 rules Block413.entries rules_valid Block413.bitmap Block413.checked k (by omega) (by omega) (by omega) hp hg
      ·
        by_cases h415 : k < 27225191
        ·
          exact block_sound 27159655 65536 rules Block414.entries rules_valid Block414.bitmap Block414.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 27225191 65536 rules Block415.entries rules_valid Block415.bitmap Block415.checked k (by omega) (by omega) (by omega) hp hg

end Bound3.Group025
