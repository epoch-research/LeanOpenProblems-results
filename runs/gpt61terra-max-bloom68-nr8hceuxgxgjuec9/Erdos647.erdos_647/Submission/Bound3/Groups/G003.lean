import Submission.Bound3.Blocks.B048
import Submission.Bound3.Blocks.B049
import Submission.Bound3.Blocks.B050
import Submission.Bound3.Blocks.B051
import Submission.Bound3.Blocks.B052
import Submission.Bound3.Blocks.B053
import Submission.Bound3.Blocks.B054
import Submission.Bound3.Blocks.B055
import Submission.Bound3.Blocks.B056
import Submission.Bound3.Blocks.B057
import Submission.Bound3.Blocks.B058
import Submission.Bound3.Blocks.B059
import Submission.Bound3.Blocks.B060
import Submission.Bound3.Blocks.B061
import Submission.Bound3.Blocks.B062
import Submission.Bound3.Blocks.B063

/-! Logical assembly of checked blocks 48 through 63. -/
namespace Bound3.Group003
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem excluded (k : ℕ) (hlo : 3173479 ≤ k) (hhi : k < 4222055)
    (hp : SixPrimes k) (hg : Erdos647Bound.Good24 (Erdos647Bound.M * k)) : False := by
  by_cases h056 : k < 3697767
  ·
    by_cases h052 : k < 3435623
    ·
      by_cases h050 : k < 3304551
      ·
        by_cases h049 : k < 3239015
        ·
          exact block_sound 3173479 65536 rules Block048.entries rules_valid Block048.bitmap Block048.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 3239015 65536 rules Block049.entries rules_valid Block049.bitmap Block049.checked k (by omega) (by omega) (by omega) hp hg
      ·
        by_cases h051 : k < 3370087
        ·
          exact block_sound 3304551 65536 rules Block050.entries rules_valid Block050.bitmap Block050.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 3370087 65536 rules Block051.entries rules_valid Block051.bitmap Block051.checked k (by omega) (by omega) (by omega) hp hg
    ·
      by_cases h054 : k < 3566695
      ·
        by_cases h053 : k < 3501159
        ·
          exact block_sound 3435623 65536 rules Block052.entries rules_valid Block052.bitmap Block052.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 3501159 65536 rules Block053.entries rules_valid Block053.bitmap Block053.checked k (by omega) (by omega) (by omega) hp hg
      ·
        by_cases h055 : k < 3632231
        ·
          exact block_sound 3566695 65536 rules Block054.entries rules_valid Block054.bitmap Block054.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 3632231 65536 rules Block055.entries rules_valid Block055.bitmap Block055.checked k (by omega) (by omega) (by omega) hp hg
  ·
    by_cases h060 : k < 3959911
    ·
      by_cases h058 : k < 3828839
      ·
        by_cases h057 : k < 3763303
        ·
          exact block_sound 3697767 65536 rules Block056.entries rules_valid Block056.bitmap Block056.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 3763303 65536 rules Block057.entries rules_valid Block057.bitmap Block057.checked k (by omega) (by omega) (by omega) hp hg
      ·
        by_cases h059 : k < 3894375
        ·
          exact block_sound 3828839 65536 rules Block058.entries rules_valid Block058.bitmap Block058.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 3894375 65536 rules Block059.entries rules_valid Block059.bitmap Block059.checked k (by omega) (by omega) (by omega) hp hg
    ·
      by_cases h062 : k < 4090983
      ·
        by_cases h061 : k < 4025447
        ·
          exact block_sound 3959911 65536 rules Block060.entries rules_valid Block060.bitmap Block060.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 4025447 65536 rules Block061.entries rules_valid Block061.bitmap Block061.checked k (by omega) (by omega) (by omega) hp hg
      ·
        by_cases h063 : k < 4156519
        ·
          exact block_sound 4090983 65536 rules Block062.entries rules_valid Block062.bitmap Block062.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 4156519 65536 rules Block063.entries rules_valid Block063.bitmap Block063.checked k (by omega) (by omega) (by omega) hp hg

end Bound3.Group003
