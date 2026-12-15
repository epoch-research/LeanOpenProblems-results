import Submission.Bound3.Blocks.B368
import Submission.Bound3.Blocks.B369
import Submission.Bound3.Blocks.B370
import Submission.Bound3.Blocks.B371
import Submission.Bound3.Blocks.B372
import Submission.Bound3.Blocks.B373
import Submission.Bound3.Blocks.B374
import Submission.Bound3.Blocks.B375
import Submission.Bound3.Blocks.B376
import Submission.Bound3.Blocks.B377
import Submission.Bound3.Blocks.B378
import Submission.Bound3.Blocks.B379
import Submission.Bound3.Blocks.B380
import Submission.Bound3.Blocks.B381
import Submission.Bound3.Blocks.B382
import Submission.Bound3.Blocks.B383

/-! Logical assembly of checked blocks 368 through 383. -/
namespace Bound3.Group023
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem excluded (k : ℕ) (hlo : 24144999 ≤ k) (hhi : k < 25193575)
    (hp : SixPrimes k) (hg : Erdos647Bound.Good24 (Erdos647Bound.M * k)) : False := by
  by_cases h376 : k < 24669287
  ·
    by_cases h372 : k < 24407143
    ·
      by_cases h370 : k < 24276071
      ·
        by_cases h369 : k < 24210535
        ·
          exact block_sound 24144999 65536 rules Block368.entries rules_valid Block368.bitmap Block368.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 24210535 65536 rules Block369.entries rules_valid Block369.bitmap Block369.checked k (by omega) (by omega) (by omega) hp hg
      ·
        by_cases h371 : k < 24341607
        ·
          exact block_sound 24276071 65536 rules Block370.entries rules_valid Block370.bitmap Block370.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 24341607 65536 rules Block371.entries rules_valid Block371.bitmap Block371.checked k (by omega) (by omega) (by omega) hp hg
    ·
      by_cases h374 : k < 24538215
      ·
        by_cases h373 : k < 24472679
        ·
          exact block_sound 24407143 65536 rules Block372.entries rules_valid Block372.bitmap Block372.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 24472679 65536 rules Block373.entries rules_valid Block373.bitmap Block373.checked k (by omega) (by omega) (by omega) hp hg
      ·
        by_cases h375 : k < 24603751
        ·
          exact block_sound 24538215 65536 rules Block374.entries rules_valid Block374.bitmap Block374.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 24603751 65536 rules Block375.entries rules_valid Block375.bitmap Block375.checked k (by omega) (by omega) (by omega) hp hg
  ·
    by_cases h380 : k < 24931431
    ·
      by_cases h378 : k < 24800359
      ·
        by_cases h377 : k < 24734823
        ·
          exact block_sound 24669287 65536 rules Block376.entries rules_valid Block376.bitmap Block376.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 24734823 65536 rules Block377.entries rules_valid Block377.bitmap Block377.checked k (by omega) (by omega) (by omega) hp hg
      ·
        by_cases h379 : k < 24865895
        ·
          exact block_sound 24800359 65536 rules Block378.entries rules_valid Block378.bitmap Block378.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 24865895 65536 rules Block379.entries rules_valid Block379.bitmap Block379.checked k (by omega) (by omega) (by omega) hp hg
    ·
      by_cases h382 : k < 25062503
      ·
        by_cases h381 : k < 24996967
        ·
          exact block_sound 24931431 65536 rules Block380.entries rules_valid Block380.bitmap Block380.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 24996967 65536 rules Block381.entries rules_valid Block381.bitmap Block381.checked k (by omega) (by omega) (by omega) hp hg
      ·
        by_cases h383 : k < 25128039
        ·
          exact block_sound 25062503 65536 rules Block382.entries rules_valid Block382.bitmap Block382.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 25128039 65536 rules Block383.entries rules_valid Block383.bitmap Block383.checked k (by omega) (by omega) (by omega) hp hg

end Bound3.Group023
