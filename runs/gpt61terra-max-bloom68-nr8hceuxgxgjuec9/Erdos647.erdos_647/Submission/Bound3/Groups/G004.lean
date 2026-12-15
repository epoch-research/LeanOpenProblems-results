import Submission.Bound3.Blocks.B064
import Submission.Bound3.Blocks.B065
import Submission.Bound3.Blocks.B066
import Submission.Bound3.Blocks.B067
import Submission.Bound3.Blocks.B068
import Submission.Bound3.Blocks.B069
import Submission.Bound3.Blocks.B070
import Submission.Bound3.Blocks.B071
import Submission.Bound3.Blocks.B072
import Submission.Bound3.Blocks.B073
import Submission.Bound3.Blocks.B074
import Submission.Bound3.Blocks.B075
import Submission.Bound3.Blocks.B076
import Submission.Bound3.Blocks.B077
import Submission.Bound3.Blocks.B078
import Submission.Bound3.Blocks.B079

/-! Logical assembly of checked blocks 64 through 79. -/
namespace Bound3.Group004
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem excluded (k : ℕ) (hlo : 4222055 ≤ k) (hhi : k < 5270631)
    (hp : SixPrimes k) (hg : Erdos647Bound.Good24 (Erdos647Bound.M * k)) : False := by
  by_cases h072 : k < 4746343
  ·
    by_cases h068 : k < 4484199
    ·
      by_cases h066 : k < 4353127
      ·
        by_cases h065 : k < 4287591
        ·
          exact block_sound 4222055 65536 rules Block064.entries rules_valid Block064.bitmap Block064.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 4287591 65536 rules Block065.entries rules_valid Block065.bitmap Block065.checked k (by omega) (by omega) (by omega) hp hg
      ·
        by_cases h067 : k < 4418663
        ·
          exact block_sound 4353127 65536 rules Block066.entries rules_valid Block066.bitmap Block066.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 4418663 65536 rules Block067.entries rules_valid Block067.bitmap Block067.checked k (by omega) (by omega) (by omega) hp hg
    ·
      by_cases h070 : k < 4615271
      ·
        by_cases h069 : k < 4549735
        ·
          exact block_sound 4484199 65536 rules Block068.entries rules_valid Block068.bitmap Block068.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 4549735 65536 rules Block069.entries rules_valid Block069.bitmap Block069.checked k (by omega) (by omega) (by omega) hp hg
      ·
        by_cases h071 : k < 4680807
        ·
          exact block_sound 4615271 65536 rules Block070.entries rules_valid Block070.bitmap Block070.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 4680807 65536 rules Block071.entries rules_valid Block071.bitmap Block071.checked k (by omega) (by omega) (by omega) hp hg
  ·
    by_cases h076 : k < 5008487
    ·
      by_cases h074 : k < 4877415
      ·
        by_cases h073 : k < 4811879
        ·
          exact block_sound 4746343 65536 rules Block072.entries rules_valid Block072.bitmap Block072.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 4811879 65536 rules Block073.entries rules_valid Block073.bitmap Block073.checked k (by omega) (by omega) (by omega) hp hg
      ·
        by_cases h075 : k < 4942951
        ·
          exact block_sound 4877415 65536 rules Block074.entries rules_valid Block074.bitmap Block074.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 4942951 65536 rules Block075.entries rules_valid Block075.bitmap Block075.checked k (by omega) (by omega) (by omega) hp hg
    ·
      by_cases h078 : k < 5139559
      ·
        by_cases h077 : k < 5074023
        ·
          exact block_sound 5008487 65536 rules Block076.entries rules_valid Block076.bitmap Block076.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 5074023 65536 rules Block077.entries rules_valid Block077.bitmap Block077.checked k (by omega) (by omega) (by omega) hp hg
      ·
        by_cases h079 : k < 5205095
        ·
          exact block_sound 5139559 65536 rules Block078.entries rules_valid Block078.bitmap Block078.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 5205095 65536 rules Block079.entries rules_valid Block079.bitmap Block079.checked k (by omega) (by omega) (by omega) hp hg

end Bound3.Group004
