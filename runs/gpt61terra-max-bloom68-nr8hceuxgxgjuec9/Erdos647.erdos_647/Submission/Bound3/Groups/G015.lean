import Submission.Bound3.Blocks.B240
import Submission.Bound3.Blocks.B241
import Submission.Bound3.Blocks.B242
import Submission.Bound3.Blocks.B243
import Submission.Bound3.Blocks.B244
import Submission.Bound3.Blocks.B245
import Submission.Bound3.Blocks.B246
import Submission.Bound3.Blocks.B247
import Submission.Bound3.Blocks.B248
import Submission.Bound3.Blocks.B249
import Submission.Bound3.Blocks.B250
import Submission.Bound3.Blocks.B251
import Submission.Bound3.Blocks.B252
import Submission.Bound3.Blocks.B253
import Submission.Bound3.Blocks.B254
import Submission.Bound3.Blocks.B255

/-! Logical assembly of checked blocks 240 through 255. -/
namespace Bound3.Group015
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem excluded (k : ℕ) (hlo : 15756391 ≤ k) (hhi : k < 16804967)
    (hp : SixPrimes k) (hg : Erdos647Bound.Good24 (Erdos647Bound.M * k)) : False := by
  by_cases h248 : k < 16280679
  ·
    by_cases h244 : k < 16018535
    ·
      by_cases h242 : k < 15887463
      ·
        by_cases h241 : k < 15821927
        ·
          exact block_sound 15756391 65536 rules Block240.entries rules_valid Block240.bitmap Block240.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 15821927 65536 rules Block241.entries rules_valid Block241.bitmap Block241.checked k (by omega) (by omega) (by omega) hp hg
      ·
        by_cases h243 : k < 15952999
        ·
          exact block_sound 15887463 65536 rules Block242.entries rules_valid Block242.bitmap Block242.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 15952999 65536 rules Block243.entries rules_valid Block243.bitmap Block243.checked k (by omega) (by omega) (by omega) hp hg
    ·
      by_cases h246 : k < 16149607
      ·
        by_cases h245 : k < 16084071
        ·
          exact block_sound 16018535 65536 rules Block244.entries rules_valid Block244.bitmap Block244.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 16084071 65536 rules Block245.entries rules_valid Block245.bitmap Block245.checked k (by omega) (by omega) (by omega) hp hg
      ·
        by_cases h247 : k < 16215143
        ·
          exact block_sound 16149607 65536 rules Block246.entries rules_valid Block246.bitmap Block246.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 16215143 65536 rules Block247.entries rules_valid Block247.bitmap Block247.checked k (by omega) (by omega) (by omega) hp hg
  ·
    by_cases h252 : k < 16542823
    ·
      by_cases h250 : k < 16411751
      ·
        by_cases h249 : k < 16346215
        ·
          exact block_sound 16280679 65536 rules Block248.entries rules_valid Block248.bitmap Block248.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 16346215 65536 rules Block249.entries rules_valid Block249.bitmap Block249.checked k (by omega) (by omega) (by omega) hp hg
      ·
        by_cases h251 : k < 16477287
        ·
          exact block_sound 16411751 65536 rules Block250.entries rules_valid Block250.bitmap Block250.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 16477287 65536 rules Block251.entries rules_valid Block251.bitmap Block251.checked k (by omega) (by omega) (by omega) hp hg
    ·
      by_cases h254 : k < 16673895
      ·
        by_cases h253 : k < 16608359
        ·
          exact block_sound 16542823 65536 rules Block252.entries rules_valid Block252.bitmap Block252.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 16608359 65536 rules Block253.entries rules_valid Block253.bitmap Block253.checked k (by omega) (by omega) (by omega) hp hg
      ·
        by_cases h255 : k < 16739431
        ·
          exact block_sound 16673895 65536 rules Block254.entries rules_valid Block254.bitmap Block254.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 16739431 65536 rules Block255.entries rules_valid Block255.bitmap Block255.checked k (by omega) (by omega) (by omega) hp hg

end Bound3.Group015
