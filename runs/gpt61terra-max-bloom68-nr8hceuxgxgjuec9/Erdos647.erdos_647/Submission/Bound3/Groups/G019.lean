import Submission.Bound3.Blocks.B304
import Submission.Bound3.Blocks.B305
import Submission.Bound3.Blocks.B306
import Submission.Bound3.Blocks.B307
import Submission.Bound3.Blocks.B308
import Submission.Bound3.Blocks.B309
import Submission.Bound3.Blocks.B310
import Submission.Bound3.Blocks.B311
import Submission.Bound3.Blocks.B312
import Submission.Bound3.Blocks.B313
import Submission.Bound3.Blocks.B314
import Submission.Bound3.Blocks.B315
import Submission.Bound3.Blocks.B316
import Submission.Bound3.Blocks.B317
import Submission.Bound3.Blocks.B318
import Submission.Bound3.Blocks.B319

/-! Logical assembly of checked blocks 304 through 319. -/
namespace Bound3.Group019
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem excluded (k : ℕ) (hlo : 19950695 ≤ k) (hhi : k < 20999271)
    (hp : SixPrimes k) (hg : Erdos647Bound.Good24 (Erdos647Bound.M * k)) : False := by
  by_cases h312 : k < 20474983
  ·
    by_cases h308 : k < 20212839
    ·
      by_cases h306 : k < 20081767
      ·
        by_cases h305 : k < 20016231
        ·
          exact block_sound 19950695 65536 rules Block304.entries rules_valid Block304.bitmap Block304.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 20016231 65536 rules Block305.entries rules_valid Block305.bitmap Block305.checked k (by omega) (by omega) (by omega) hp hg
      ·
        by_cases h307 : k < 20147303
        ·
          exact block_sound 20081767 65536 rules Block306.entries rules_valid Block306.bitmap Block306.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 20147303 65536 rules Block307.entries rules_valid Block307.bitmap Block307.checked k (by omega) (by omega) (by omega) hp hg
    ·
      by_cases h310 : k < 20343911
      ·
        by_cases h309 : k < 20278375
        ·
          exact block_sound 20212839 65536 rules Block308.entries rules_valid Block308.bitmap Block308.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 20278375 65536 rules Block309.entries rules_valid Block309.bitmap Block309.checked k (by omega) (by omega) (by omega) hp hg
      ·
        by_cases h311 : k < 20409447
        ·
          exact block_sound 20343911 65536 rules Block310.entries rules_valid Block310.bitmap Block310.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 20409447 65536 rules Block311.entries rules_valid Block311.bitmap Block311.checked k (by omega) (by omega) (by omega) hp hg
  ·
    by_cases h316 : k < 20737127
    ·
      by_cases h314 : k < 20606055
      ·
        by_cases h313 : k < 20540519
        ·
          exact block_sound 20474983 65536 rules Block312.entries rules_valid Block312.bitmap Block312.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 20540519 65536 rules Block313.entries rules_valid Block313.bitmap Block313.checked k (by omega) (by omega) (by omega) hp hg
      ·
        by_cases h315 : k < 20671591
        ·
          exact block_sound 20606055 65536 rules Block314.entries rules_valid Block314.bitmap Block314.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 20671591 65536 rules Block315.entries rules_valid Block315.bitmap Block315.checked k (by omega) (by omega) (by omega) hp hg
    ·
      by_cases h318 : k < 20868199
      ·
        by_cases h317 : k < 20802663
        ·
          exact block_sound 20737127 65536 rules Block316.entries rules_valid Block316.bitmap Block316.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 20802663 65536 rules Block317.entries rules_valid Block317.bitmap Block317.checked k (by omega) (by omega) (by omega) hp hg
      ·
        by_cases h319 : k < 20933735
        ·
          exact block_sound 20868199 65536 rules Block318.entries rules_valid Block318.bitmap Block318.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 20933735 65536 rules Block319.entries rules_valid Block319.bitmap Block319.checked k (by omega) (by omega) (by omega) hp hg

end Bound3.Group019
