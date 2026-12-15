import Submission.Bound3.Blocks.B160
import Submission.Bound3.Blocks.B161
import Submission.Bound3.Blocks.B162
import Submission.Bound3.Blocks.B163
import Submission.Bound3.Blocks.B164
import Submission.Bound3.Blocks.B165
import Submission.Bound3.Blocks.B166
import Submission.Bound3.Blocks.B167
import Submission.Bound3.Blocks.B168
import Submission.Bound3.Blocks.B169
import Submission.Bound3.Blocks.B170
import Submission.Bound3.Blocks.B171
import Submission.Bound3.Blocks.B172
import Submission.Bound3.Blocks.B173
import Submission.Bound3.Blocks.B174
import Submission.Bound3.Blocks.B175

/-! Logical assembly of checked blocks 160 through 175. -/
namespace Bound3.Group010
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem excluded (k : ℕ) (hlo : 10513511 ≤ k) (hhi : k < 11562087)
    (hp : SixPrimes k) (hg : Erdos647Bound.Good24 (Erdos647Bound.M * k)) : False := by
  by_cases h168 : k < 11037799
  ·
    by_cases h164 : k < 10775655
    ·
      by_cases h162 : k < 10644583
      ·
        by_cases h161 : k < 10579047
        ·
          exact block_sound 10513511 65536 rules Block160.entries rules_valid Block160.bitmap Block160.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 10579047 65536 rules Block161.entries rules_valid Block161.bitmap Block161.checked k (by omega) (by omega) (by omega) hp hg
      ·
        by_cases h163 : k < 10710119
        ·
          exact block_sound 10644583 65536 rules Block162.entries rules_valid Block162.bitmap Block162.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 10710119 65536 rules Block163.entries rules_valid Block163.bitmap Block163.checked k (by omega) (by omega) (by omega) hp hg
    ·
      by_cases h166 : k < 10906727
      ·
        by_cases h165 : k < 10841191
        ·
          exact block_sound 10775655 65536 rules Block164.entries rules_valid Block164.bitmap Block164.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 10841191 65536 rules Block165.entries rules_valid Block165.bitmap Block165.checked k (by omega) (by omega) (by omega) hp hg
      ·
        by_cases h167 : k < 10972263
        ·
          exact block_sound 10906727 65536 rules Block166.entries rules_valid Block166.bitmap Block166.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 10972263 65536 rules Block167.entries rules_valid Block167.bitmap Block167.checked k (by omega) (by omega) (by omega) hp hg
  ·
    by_cases h172 : k < 11299943
    ·
      by_cases h170 : k < 11168871
      ·
        by_cases h169 : k < 11103335
        ·
          exact block_sound 11037799 65536 rules Block168.entries rules_valid Block168.bitmap Block168.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 11103335 65536 rules Block169.entries rules_valid Block169.bitmap Block169.checked k (by omega) (by omega) (by omega) hp hg
      ·
        by_cases h171 : k < 11234407
        ·
          exact block_sound 11168871 65536 rules Block170.entries rules_valid Block170.bitmap Block170.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 11234407 65536 rules Block171.entries rules_valid Block171.bitmap Block171.checked k (by omega) (by omega) (by omega) hp hg
    ·
      by_cases h174 : k < 11431015
      ·
        by_cases h173 : k < 11365479
        ·
          exact block_sound 11299943 65536 rules Block172.entries rules_valid Block172.bitmap Block172.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 11365479 65536 rules Block173.entries rules_valid Block173.bitmap Block173.checked k (by omega) (by omega) (by omega) hp hg
      ·
        by_cases h175 : k < 11496551
        ·
          exact block_sound 11431015 65536 rules Block174.entries rules_valid Block174.bitmap Block174.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 11496551 65536 rules Block175.entries rules_valid Block175.bitmap Block175.checked k (by omega) (by omega) (by omega) hp hg

end Bound3.Group010
