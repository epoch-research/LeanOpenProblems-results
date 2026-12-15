import Submission.Bound3.Blocks.B208
import Submission.Bound3.Blocks.B209
import Submission.Bound3.Blocks.B210
import Submission.Bound3.Blocks.B211
import Submission.Bound3.Blocks.B212
import Submission.Bound3.Blocks.B213
import Submission.Bound3.Blocks.B214
import Submission.Bound3.Blocks.B215
import Submission.Bound3.Blocks.B216
import Submission.Bound3.Blocks.B217
import Submission.Bound3.Blocks.B218
import Submission.Bound3.Blocks.B219
import Submission.Bound3.Blocks.B220
import Submission.Bound3.Blocks.B221
import Submission.Bound3.Blocks.B222
import Submission.Bound3.Blocks.B223

/-! Logical assembly of checked blocks 208 through 223. -/
namespace Bound3.Group013
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem excluded (k : ℕ) (hlo : 13659239 ≤ k) (hhi : k < 14707815)
    (hp : SixPrimes k) (hg : Erdos647Bound.Good24 (Erdos647Bound.M * k)) : False := by
  by_cases h216 : k < 14183527
  ·
    by_cases h212 : k < 13921383
    ·
      by_cases h210 : k < 13790311
      ·
        by_cases h209 : k < 13724775
        ·
          exact block_sound 13659239 65536 rules Block208.entries rules_valid Block208.bitmap Block208.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 13724775 65536 rules Block209.entries rules_valid Block209.bitmap Block209.checked k (by omega) (by omega) (by omega) hp hg
      ·
        by_cases h211 : k < 13855847
        ·
          exact block_sound 13790311 65536 rules Block210.entries rules_valid Block210.bitmap Block210.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 13855847 65536 rules Block211.entries rules_valid Block211.bitmap Block211.checked k (by omega) (by omega) (by omega) hp hg
    ·
      by_cases h214 : k < 14052455
      ·
        by_cases h213 : k < 13986919
        ·
          exact block_sound 13921383 65536 rules Block212.entries rules_valid Block212.bitmap Block212.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 13986919 65536 rules Block213.entries rules_valid Block213.bitmap Block213.checked k (by omega) (by omega) (by omega) hp hg
      ·
        by_cases h215 : k < 14117991
        ·
          exact block_sound 14052455 65536 rules Block214.entries rules_valid Block214.bitmap Block214.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 14117991 65536 rules Block215.entries rules_valid Block215.bitmap Block215.checked k (by omega) (by omega) (by omega) hp hg
  ·
    by_cases h220 : k < 14445671
    ·
      by_cases h218 : k < 14314599
      ·
        by_cases h217 : k < 14249063
        ·
          exact block_sound 14183527 65536 rules Block216.entries rules_valid Block216.bitmap Block216.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 14249063 65536 rules Block217.entries rules_valid Block217.bitmap Block217.checked k (by omega) (by omega) (by omega) hp hg
      ·
        by_cases h219 : k < 14380135
        ·
          exact block_sound 14314599 65536 rules Block218.entries rules_valid Block218.bitmap Block218.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 14380135 65536 rules Block219.entries rules_valid Block219.bitmap Block219.checked k (by omega) (by omega) (by omega) hp hg
    ·
      by_cases h222 : k < 14576743
      ·
        by_cases h221 : k < 14511207
        ·
          exact block_sound 14445671 65536 rules Block220.entries rules_valid Block220.bitmap Block220.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 14511207 65536 rules Block221.entries rules_valid Block221.bitmap Block221.checked k (by omega) (by omega) (by omega) hp hg
      ·
        by_cases h223 : k < 14642279
        ·
          exact block_sound 14576743 65536 rules Block222.entries rules_valid Block222.bitmap Block222.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 14642279 65536 rules Block223.entries rules_valid Block223.bitmap Block223.checked k (by omega) (by omega) (by omega) hp hg

end Bound3.Group013
