import Submission.Bound3.Blocks.B192
import Submission.Bound3.Blocks.B193
import Submission.Bound3.Blocks.B194
import Submission.Bound3.Blocks.B195
import Submission.Bound3.Blocks.B196
import Submission.Bound3.Blocks.B197
import Submission.Bound3.Blocks.B198
import Submission.Bound3.Blocks.B199
import Submission.Bound3.Blocks.B200
import Submission.Bound3.Blocks.B201
import Submission.Bound3.Blocks.B202
import Submission.Bound3.Blocks.B203
import Submission.Bound3.Blocks.B204
import Submission.Bound3.Blocks.B205
import Submission.Bound3.Blocks.B206
import Submission.Bound3.Blocks.B207

/-! Logical assembly of checked blocks 192 through 207. -/
namespace Bound3.Group012
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem excluded (k : ℕ) (hlo : 12610663 ≤ k) (hhi : k < 13659239)
    (hp : SixPrimes k) (hg : Erdos647Bound.Good24 (Erdos647Bound.M * k)) : False := by
  by_cases h200 : k < 13134951
  ·
    by_cases h196 : k < 12872807
    ·
      by_cases h194 : k < 12741735
      ·
        by_cases h193 : k < 12676199
        ·
          exact block_sound 12610663 65536 rules Block192.entries rules_valid Block192.bitmap Block192.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 12676199 65536 rules Block193.entries rules_valid Block193.bitmap Block193.checked k (by omega) (by omega) (by omega) hp hg
      ·
        by_cases h195 : k < 12807271
        ·
          exact block_sound 12741735 65536 rules Block194.entries rules_valid Block194.bitmap Block194.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 12807271 65536 rules Block195.entries rules_valid Block195.bitmap Block195.checked k (by omega) (by omega) (by omega) hp hg
    ·
      by_cases h198 : k < 13003879
      ·
        by_cases h197 : k < 12938343
        ·
          exact block_sound 12872807 65536 rules Block196.entries rules_valid Block196.bitmap Block196.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 12938343 65536 rules Block197.entries rules_valid Block197.bitmap Block197.checked k (by omega) (by omega) (by omega) hp hg
      ·
        by_cases h199 : k < 13069415
        ·
          exact block_sound 13003879 65536 rules Block198.entries rules_valid Block198.bitmap Block198.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 13069415 65536 rules Block199.entries rules_valid Block199.bitmap Block199.checked k (by omega) (by omega) (by omega) hp hg
  ·
    by_cases h204 : k < 13397095
    ·
      by_cases h202 : k < 13266023
      ·
        by_cases h201 : k < 13200487
        ·
          exact block_sound 13134951 65536 rules Block200.entries rules_valid Block200.bitmap Block200.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 13200487 65536 rules Block201.entries rules_valid Block201.bitmap Block201.checked k (by omega) (by omega) (by omega) hp hg
      ·
        by_cases h203 : k < 13331559
        ·
          exact block_sound 13266023 65536 rules Block202.entries rules_valid Block202.bitmap Block202.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 13331559 65536 rules Block203.entries rules_valid Block203.bitmap Block203.checked k (by omega) (by omega) (by omega) hp hg
    ·
      by_cases h206 : k < 13528167
      ·
        by_cases h205 : k < 13462631
        ·
          exact block_sound 13397095 65536 rules Block204.entries rules_valid Block204.bitmap Block204.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 13462631 65536 rules Block205.entries rules_valid Block205.bitmap Block205.checked k (by omega) (by omega) (by omega) hp hg
      ·
        by_cases h207 : k < 13593703
        ·
          exact block_sound 13528167 65536 rules Block206.entries rules_valid Block206.bitmap Block206.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 13593703 65536 rules Block207.entries rules_valid Block207.bitmap Block207.checked k (by omega) (by omega) (by omega) hp hg

end Bound3.Group012
