import Submission.Bound3.Blocks.B384
import Submission.Bound3.Blocks.B385
import Submission.Bound3.Blocks.B386
import Submission.Bound3.Blocks.B387
import Submission.Bound3.Blocks.B388
import Submission.Bound3.Blocks.B389
import Submission.Bound3.Blocks.B390
import Submission.Bound3.Blocks.B391
import Submission.Bound3.Blocks.B392
import Submission.Bound3.Blocks.B393
import Submission.Bound3.Blocks.B394
import Submission.Bound3.Blocks.B395
import Submission.Bound3.Blocks.B396
import Submission.Bound3.Blocks.B397
import Submission.Bound3.Blocks.B398
import Submission.Bound3.Blocks.B399

/-! Logical assembly of checked blocks 384 through 399. -/
namespace Bound3.Group024
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem excluded (k : ℕ) (hlo : 25193575 ≤ k) (hhi : k < 26242151)
    (hp : SixPrimes k) (hg : Erdos647Bound.Good24 (Erdos647Bound.M * k)) : False := by
  by_cases h392 : k < 25717863
  ·
    by_cases h388 : k < 25455719
    ·
      by_cases h386 : k < 25324647
      ·
        by_cases h385 : k < 25259111
        ·
          exact block_sound 25193575 65536 rules Block384.entries rules_valid Block384.bitmap Block384.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 25259111 65536 rules Block385.entries rules_valid Block385.bitmap Block385.checked k (by omega) (by omega) (by omega) hp hg
      ·
        by_cases h387 : k < 25390183
        ·
          exact block_sound 25324647 65536 rules Block386.entries rules_valid Block386.bitmap Block386.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 25390183 65536 rules Block387.entries rules_valid Block387.bitmap Block387.checked k (by omega) (by omega) (by omega) hp hg
    ·
      by_cases h390 : k < 25586791
      ·
        by_cases h389 : k < 25521255
        ·
          exact block_sound 25455719 65536 rules Block388.entries rules_valid Block388.bitmap Block388.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 25521255 65536 rules Block389.entries rules_valid Block389.bitmap Block389.checked k (by omega) (by omega) (by omega) hp hg
      ·
        by_cases h391 : k < 25652327
        ·
          exact block_sound 25586791 65536 rules Block390.entries rules_valid Block390.bitmap Block390.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 25652327 65536 rules Block391.entries rules_valid Block391.bitmap Block391.checked k (by omega) (by omega) (by omega) hp hg
  ·
    by_cases h396 : k < 25980007
    ·
      by_cases h394 : k < 25848935
      ·
        by_cases h393 : k < 25783399
        ·
          exact block_sound 25717863 65536 rules Block392.entries rules_valid Block392.bitmap Block392.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 25783399 65536 rules Block393.entries rules_valid Block393.bitmap Block393.checked k (by omega) (by omega) (by omega) hp hg
      ·
        by_cases h395 : k < 25914471
        ·
          exact block_sound 25848935 65536 rules Block394.entries rules_valid Block394.bitmap Block394.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 25914471 65536 rules Block395.entries rules_valid Block395.bitmap Block395.checked k (by omega) (by omega) (by omega) hp hg
    ·
      by_cases h398 : k < 26111079
      ·
        by_cases h397 : k < 26045543
        ·
          exact block_sound 25980007 65536 rules Block396.entries rules_valid Block396.bitmap Block396.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 26045543 65536 rules Block397.entries rules_valid Block397.bitmap Block397.checked k (by omega) (by omega) (by omega) hp hg
      ·
        by_cases h399 : k < 26176615
        ·
          exact block_sound 26111079 65536 rules Block398.entries rules_valid Block398.bitmap Block398.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 26176615 65536 rules Block399.entries rules_valid Block399.bitmap Block399.checked k (by omega) (by omega) (by omega) hp hg

end Bound3.Group024
