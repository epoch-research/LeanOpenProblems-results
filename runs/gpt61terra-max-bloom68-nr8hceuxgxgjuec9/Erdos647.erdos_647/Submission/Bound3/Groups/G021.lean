import Submission.Bound3.Blocks.B336
import Submission.Bound3.Blocks.B337
import Submission.Bound3.Blocks.B338
import Submission.Bound3.Blocks.B339
import Submission.Bound3.Blocks.B340
import Submission.Bound3.Blocks.B341
import Submission.Bound3.Blocks.B342
import Submission.Bound3.Blocks.B343
import Submission.Bound3.Blocks.B344
import Submission.Bound3.Blocks.B345
import Submission.Bound3.Blocks.B346
import Submission.Bound3.Blocks.B347
import Submission.Bound3.Blocks.B348
import Submission.Bound3.Blocks.B349
import Submission.Bound3.Blocks.B350
import Submission.Bound3.Blocks.B351

/-! Logical assembly of checked blocks 336 through 351. -/
namespace Bound3.Group021
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem excluded (k : ℕ) (hlo : 22047847 ≤ k) (hhi : k < 23096423)
    (hp : SixPrimes k) (hg : Erdos647Bound.Good24 (Erdos647Bound.M * k)) : False := by
  by_cases h344 : k < 22572135
  ·
    by_cases h340 : k < 22309991
    ·
      by_cases h338 : k < 22178919
      ·
        by_cases h337 : k < 22113383
        ·
          exact block_sound 22047847 65536 rules Block336.entries rules_valid Block336.bitmap Block336.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 22113383 65536 rules Block337.entries rules_valid Block337.bitmap Block337.checked k (by omega) (by omega) (by omega) hp hg
      ·
        by_cases h339 : k < 22244455
        ·
          exact block_sound 22178919 65536 rules Block338.entries rules_valid Block338.bitmap Block338.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 22244455 65536 rules Block339.entries rules_valid Block339.bitmap Block339.checked k (by omega) (by omega) (by omega) hp hg
    ·
      by_cases h342 : k < 22441063
      ·
        by_cases h341 : k < 22375527
        ·
          exact block_sound 22309991 65536 rules Block340.entries rules_valid Block340.bitmap Block340.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 22375527 65536 rules Block341.entries rules_valid Block341.bitmap Block341.checked k (by omega) (by omega) (by omega) hp hg
      ·
        by_cases h343 : k < 22506599
        ·
          exact block_sound 22441063 65536 rules Block342.entries rules_valid Block342.bitmap Block342.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 22506599 65536 rules Block343.entries rules_valid Block343.bitmap Block343.checked k (by omega) (by omega) (by omega) hp hg
  ·
    by_cases h348 : k < 22834279
    ·
      by_cases h346 : k < 22703207
      ·
        by_cases h345 : k < 22637671
        ·
          exact block_sound 22572135 65536 rules Block344.entries rules_valid Block344.bitmap Block344.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 22637671 65536 rules Block345.entries rules_valid Block345.bitmap Block345.checked k (by omega) (by omega) (by omega) hp hg
      ·
        by_cases h347 : k < 22768743
        ·
          exact block_sound 22703207 65536 rules Block346.entries rules_valid Block346.bitmap Block346.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 22768743 65536 rules Block347.entries rules_valid Block347.bitmap Block347.checked k (by omega) (by omega) (by omega) hp hg
    ·
      by_cases h350 : k < 22965351
      ·
        by_cases h349 : k < 22899815
        ·
          exact block_sound 22834279 65536 rules Block348.entries rules_valid Block348.bitmap Block348.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 22899815 65536 rules Block349.entries rules_valid Block349.bitmap Block349.checked k (by omega) (by omega) (by omega) hp hg
      ·
        by_cases h351 : k < 23030887
        ·
          exact block_sound 22965351 65536 rules Block350.entries rules_valid Block350.bitmap Block350.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 23030887 65536 rules Block351.entries rules_valid Block351.bitmap Block351.checked k (by omega) (by omega) (by omega) hp hg

end Bound3.Group021
