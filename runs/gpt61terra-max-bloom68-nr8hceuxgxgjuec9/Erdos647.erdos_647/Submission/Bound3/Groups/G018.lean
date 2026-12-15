import Submission.Bound3.Blocks.B288
import Submission.Bound3.Blocks.B289
import Submission.Bound3.Blocks.B290
import Submission.Bound3.Blocks.B291
import Submission.Bound3.Blocks.B292
import Submission.Bound3.Blocks.B293
import Submission.Bound3.Blocks.B294
import Submission.Bound3.Blocks.B295
import Submission.Bound3.Blocks.B296
import Submission.Bound3.Blocks.B297
import Submission.Bound3.Blocks.B298
import Submission.Bound3.Blocks.B299
import Submission.Bound3.Blocks.B300
import Submission.Bound3.Blocks.B301
import Submission.Bound3.Blocks.B302
import Submission.Bound3.Blocks.B303

/-! Logical assembly of checked blocks 288 through 303. -/
namespace Bound3.Group018
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem excluded (k : ℕ) (hlo : 18902119 ≤ k) (hhi : k < 19950695)
    (hp : SixPrimes k) (hg : Erdos647Bound.Good24 (Erdos647Bound.M * k)) : False := by
  by_cases h296 : k < 19426407
  ·
    by_cases h292 : k < 19164263
    ·
      by_cases h290 : k < 19033191
      ·
        by_cases h289 : k < 18967655
        ·
          exact block_sound 18902119 65536 rules Block288.entries rules_valid Block288.bitmap Block288.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 18967655 65536 rules Block289.entries rules_valid Block289.bitmap Block289.checked k (by omega) (by omega) (by omega) hp hg
      ·
        by_cases h291 : k < 19098727
        ·
          exact block_sound 19033191 65536 rules Block290.entries rules_valid Block290.bitmap Block290.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 19098727 65536 rules Block291.entries rules_valid Block291.bitmap Block291.checked k (by omega) (by omega) (by omega) hp hg
    ·
      by_cases h294 : k < 19295335
      ·
        by_cases h293 : k < 19229799
        ·
          exact block_sound 19164263 65536 rules Block292.entries rules_valid Block292.bitmap Block292.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 19229799 65536 rules Block293.entries rules_valid Block293.bitmap Block293.checked k (by omega) (by omega) (by omega) hp hg
      ·
        by_cases h295 : k < 19360871
        ·
          exact block_sound 19295335 65536 rules Block294.entries rules_valid Block294.bitmap Block294.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 19360871 65536 rules Block295.entries rules_valid Block295.bitmap Block295.checked k (by omega) (by omega) (by omega) hp hg
  ·
    by_cases h300 : k < 19688551
    ·
      by_cases h298 : k < 19557479
      ·
        by_cases h297 : k < 19491943
        ·
          exact block_sound 19426407 65536 rules Block296.entries rules_valid Block296.bitmap Block296.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 19491943 65536 rules Block297.entries rules_valid Block297.bitmap Block297.checked k (by omega) (by omega) (by omega) hp hg
      ·
        by_cases h299 : k < 19623015
        ·
          exact block_sound 19557479 65536 rules Block298.entries rules_valid Block298.bitmap Block298.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 19623015 65536 rules Block299.entries rules_valid Block299.bitmap Block299.checked k (by omega) (by omega) (by omega) hp hg
    ·
      by_cases h302 : k < 19819623
      ·
        by_cases h301 : k < 19754087
        ·
          exact block_sound 19688551 65536 rules Block300.entries rules_valid Block300.bitmap Block300.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 19754087 65536 rules Block301.entries rules_valid Block301.bitmap Block301.checked k (by omega) (by omega) (by omega) hp hg
      ·
        by_cases h303 : k < 19885159
        ·
          exact block_sound 19819623 65536 rules Block302.entries rules_valid Block302.bitmap Block302.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 19885159 65536 rules Block303.entries rules_valid Block303.bitmap Block303.checked k (by omega) (by omega) (by omega) hp hg

end Bound3.Group018
