import Submission.Bound3.Blocks.B224
import Submission.Bound3.Blocks.B225
import Submission.Bound3.Blocks.B226
import Submission.Bound3.Blocks.B227
import Submission.Bound3.Blocks.B228
import Submission.Bound3.Blocks.B229
import Submission.Bound3.Blocks.B230
import Submission.Bound3.Blocks.B231
import Submission.Bound3.Blocks.B232
import Submission.Bound3.Blocks.B233
import Submission.Bound3.Blocks.B234
import Submission.Bound3.Blocks.B235
import Submission.Bound3.Blocks.B236
import Submission.Bound3.Blocks.B237
import Submission.Bound3.Blocks.B238
import Submission.Bound3.Blocks.B239

/-! Logical assembly of checked blocks 224 through 239. -/
namespace Bound3.Group014
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem excluded (k : ℕ) (hlo : 14707815 ≤ k) (hhi : k < 15756391)
    (hp : SixPrimes k) (hg : Erdos647Bound.Good24 (Erdos647Bound.M * k)) : False := by
  by_cases h232 : k < 15232103
  ·
    by_cases h228 : k < 14969959
    ·
      by_cases h226 : k < 14838887
      ·
        by_cases h225 : k < 14773351
        ·
          exact block_sound 14707815 65536 rules Block224.entries rules_valid Block224.bitmap Block224.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 14773351 65536 rules Block225.entries rules_valid Block225.bitmap Block225.checked k (by omega) (by omega) (by omega) hp hg
      ·
        by_cases h227 : k < 14904423
        ·
          exact block_sound 14838887 65536 rules Block226.entries rules_valid Block226.bitmap Block226.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 14904423 65536 rules Block227.entries rules_valid Block227.bitmap Block227.checked k (by omega) (by omega) (by omega) hp hg
    ·
      by_cases h230 : k < 15101031
      ·
        by_cases h229 : k < 15035495
        ·
          exact block_sound 14969959 65536 rules Block228.entries rules_valid Block228.bitmap Block228.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 15035495 65536 rules Block229.entries rules_valid Block229.bitmap Block229.checked k (by omega) (by omega) (by omega) hp hg
      ·
        by_cases h231 : k < 15166567
        ·
          exact block_sound 15101031 65536 rules Block230.entries rules_valid Block230.bitmap Block230.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 15166567 65536 rules Block231.entries rules_valid Block231.bitmap Block231.checked k (by omega) (by omega) (by omega) hp hg
  ·
    by_cases h236 : k < 15494247
    ·
      by_cases h234 : k < 15363175
      ·
        by_cases h233 : k < 15297639
        ·
          exact block_sound 15232103 65536 rules Block232.entries rules_valid Block232.bitmap Block232.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 15297639 65536 rules Block233.entries rules_valid Block233.bitmap Block233.checked k (by omega) (by omega) (by omega) hp hg
      ·
        by_cases h235 : k < 15428711
        ·
          exact block_sound 15363175 65536 rules Block234.entries rules_valid Block234.bitmap Block234.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 15428711 65536 rules Block235.entries rules_valid Block235.bitmap Block235.checked k (by omega) (by omega) (by omega) hp hg
    ·
      by_cases h238 : k < 15625319
      ·
        by_cases h237 : k < 15559783
        ·
          exact block_sound 15494247 65536 rules Block236.entries rules_valid Block236.bitmap Block236.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 15559783 65536 rules Block237.entries rules_valid Block237.bitmap Block237.checked k (by omega) (by omega) (by omega) hp hg
      ·
        by_cases h239 : k < 15690855
        ·
          exact block_sound 15625319 65536 rules Block238.entries rules_valid Block238.bitmap Block238.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 15690855 65536 rules Block239.entries rules_valid Block239.bitmap Block239.checked k (by omega) (by omega) (by omega) hp hg

end Bound3.Group014
