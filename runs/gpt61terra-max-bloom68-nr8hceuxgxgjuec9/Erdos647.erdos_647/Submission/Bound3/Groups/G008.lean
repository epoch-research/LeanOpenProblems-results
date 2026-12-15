import Submission.Bound3.Blocks.B128
import Submission.Bound3.Blocks.B129
import Submission.Bound3.Blocks.B130
import Submission.Bound3.Blocks.B131
import Submission.Bound3.Blocks.B132
import Submission.Bound3.Blocks.B133
import Submission.Bound3.Blocks.B134
import Submission.Bound3.Blocks.B135
import Submission.Bound3.Blocks.B136
import Submission.Bound3.Blocks.B137
import Submission.Bound3.Blocks.B138
import Submission.Bound3.Blocks.B139
import Submission.Bound3.Blocks.B140
import Submission.Bound3.Blocks.B141
import Submission.Bound3.Blocks.B142
import Submission.Bound3.Blocks.B143

/-! Logical assembly of checked blocks 128 through 143. -/
namespace Bound3.Group008
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem excluded (k : ℕ) (hlo : 8416359 ≤ k) (hhi : k < 9464935)
    (hp : SixPrimes k) (hg : Erdos647Bound.Good24 (Erdos647Bound.M * k)) : False := by
  by_cases h136 : k < 8940647
  ·
    by_cases h132 : k < 8678503
    ·
      by_cases h130 : k < 8547431
      ·
        by_cases h129 : k < 8481895
        ·
          exact block_sound 8416359 65536 rules Block128.entries rules_valid Block128.bitmap Block128.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 8481895 65536 rules Block129.entries rules_valid Block129.bitmap Block129.checked k (by omega) (by omega) (by omega) hp hg
      ·
        by_cases h131 : k < 8612967
        ·
          exact block_sound 8547431 65536 rules Block130.entries rules_valid Block130.bitmap Block130.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 8612967 65536 rules Block131.entries rules_valid Block131.bitmap Block131.checked k (by omega) (by omega) (by omega) hp hg
    ·
      by_cases h134 : k < 8809575
      ·
        by_cases h133 : k < 8744039
        ·
          exact block_sound 8678503 65536 rules Block132.entries rules_valid Block132.bitmap Block132.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 8744039 65536 rules Block133.entries rules_valid Block133.bitmap Block133.checked k (by omega) (by omega) (by omega) hp hg
      ·
        by_cases h135 : k < 8875111
        ·
          exact block_sound 8809575 65536 rules Block134.entries rules_valid Block134.bitmap Block134.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 8875111 65536 rules Block135.entries rules_valid Block135.bitmap Block135.checked k (by omega) (by omega) (by omega) hp hg
  ·
    by_cases h140 : k < 9202791
    ·
      by_cases h138 : k < 9071719
      ·
        by_cases h137 : k < 9006183
        ·
          exact block_sound 8940647 65536 rules Block136.entries rules_valid Block136.bitmap Block136.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 9006183 65536 rules Block137.entries rules_valid Block137.bitmap Block137.checked k (by omega) (by omega) (by omega) hp hg
      ·
        by_cases h139 : k < 9137255
        ·
          exact block_sound 9071719 65536 rules Block138.entries rules_valid Block138.bitmap Block138.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 9137255 65536 rules Block139.entries rules_valid Block139.bitmap Block139.checked k (by omega) (by omega) (by omega) hp hg
    ·
      by_cases h142 : k < 9333863
      ·
        by_cases h141 : k < 9268327
        ·
          exact block_sound 9202791 65536 rules Block140.entries rules_valid Block140.bitmap Block140.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 9268327 65536 rules Block141.entries rules_valid Block141.bitmap Block141.checked k (by omega) (by omega) (by omega) hp hg
      ·
        by_cases h143 : k < 9399399
        ·
          exact block_sound 9333863 65536 rules Block142.entries rules_valid Block142.bitmap Block142.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 9399399 65536 rules Block143.entries rules_valid Block143.bitmap Block143.checked k (by omega) (by omega) (by omega) hp hg

end Bound3.Group008
