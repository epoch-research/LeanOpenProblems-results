import Submission.Bound3.Blocks.B256
import Submission.Bound3.Blocks.B257
import Submission.Bound3.Blocks.B258
import Submission.Bound3.Blocks.B259
import Submission.Bound3.Blocks.B260
import Submission.Bound3.Blocks.B261
import Submission.Bound3.Blocks.B262
import Submission.Bound3.Blocks.B263
import Submission.Bound3.Blocks.B264
import Submission.Bound3.Blocks.B265
import Submission.Bound3.Blocks.B266
import Submission.Bound3.Blocks.B267
import Submission.Bound3.Blocks.B268
import Submission.Bound3.Blocks.B269
import Submission.Bound3.Blocks.B270
import Submission.Bound3.Blocks.B271

/-! Logical assembly of checked blocks 256 through 271. -/
namespace Bound3.Group016
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem excluded (k : ℕ) (hlo : 16804967 ≤ k) (hhi : k < 17853543)
    (hp : SixPrimes k) (hg : Erdos647Bound.Good24 (Erdos647Bound.M * k)) : False := by
  by_cases h264 : k < 17329255
  ·
    by_cases h260 : k < 17067111
    ·
      by_cases h258 : k < 16936039
      ·
        by_cases h257 : k < 16870503
        ·
          exact block_sound 16804967 65536 rules Block256.entries rules_valid Block256.bitmap Block256.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 16870503 65536 rules Block257.entries rules_valid Block257.bitmap Block257.checked k (by omega) (by omega) (by omega) hp hg
      ·
        by_cases h259 : k < 17001575
        ·
          exact block_sound 16936039 65536 rules Block258.entries rules_valid Block258.bitmap Block258.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 17001575 65536 rules Block259.entries rules_valid Block259.bitmap Block259.checked k (by omega) (by omega) (by omega) hp hg
    ·
      by_cases h262 : k < 17198183
      ·
        by_cases h261 : k < 17132647
        ·
          exact block_sound 17067111 65536 rules Block260.entries rules_valid Block260.bitmap Block260.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 17132647 65536 rules Block261.entries rules_valid Block261.bitmap Block261.checked k (by omega) (by omega) (by omega) hp hg
      ·
        by_cases h263 : k < 17263719
        ·
          exact block_sound 17198183 65536 rules Block262.entries rules_valid Block262.bitmap Block262.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 17263719 65536 rules Block263.entries rules_valid Block263.bitmap Block263.checked k (by omega) (by omega) (by omega) hp hg
  ·
    by_cases h268 : k < 17591399
    ·
      by_cases h266 : k < 17460327
      ·
        by_cases h265 : k < 17394791
        ·
          exact block_sound 17329255 65536 rules Block264.entries rules_valid Block264.bitmap Block264.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 17394791 65536 rules Block265.entries rules_valid Block265.bitmap Block265.checked k (by omega) (by omega) (by omega) hp hg
      ·
        by_cases h267 : k < 17525863
        ·
          exact block_sound 17460327 65536 rules Block266.entries rules_valid Block266.bitmap Block266.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 17525863 65536 rules Block267.entries rules_valid Block267.bitmap Block267.checked k (by omega) (by omega) (by omega) hp hg
    ·
      by_cases h270 : k < 17722471
      ·
        by_cases h269 : k < 17656935
        ·
          exact block_sound 17591399 65536 rules Block268.entries rules_valid Block268.bitmap Block268.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 17656935 65536 rules Block269.entries rules_valid Block269.bitmap Block269.checked k (by omega) (by omega) (by omega) hp hg
      ·
        by_cases h271 : k < 17788007
        ·
          exact block_sound 17722471 65536 rules Block270.entries rules_valid Block270.bitmap Block270.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 17788007 65536 rules Block271.entries rules_valid Block271.bitmap Block271.checked k (by omega) (by omega) (by omega) hp hg

end Bound3.Group016
