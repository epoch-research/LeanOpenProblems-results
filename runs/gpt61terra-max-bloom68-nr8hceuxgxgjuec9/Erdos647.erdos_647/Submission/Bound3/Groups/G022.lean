import Submission.Bound3.Blocks.B352
import Submission.Bound3.Blocks.B353
import Submission.Bound3.Blocks.B354
import Submission.Bound3.Blocks.B355
import Submission.Bound3.Blocks.B356
import Submission.Bound3.Blocks.B357
import Submission.Bound3.Blocks.B358
import Submission.Bound3.Blocks.B359
import Submission.Bound3.Blocks.B360
import Submission.Bound3.Blocks.B361
import Submission.Bound3.Blocks.B362
import Submission.Bound3.Blocks.B363
import Submission.Bound3.Blocks.B364
import Submission.Bound3.Blocks.B365
import Submission.Bound3.Blocks.B366
import Submission.Bound3.Blocks.B367

/-! Logical assembly of checked blocks 352 through 367. -/
namespace Bound3.Group022
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem excluded (k : ℕ) (hlo : 23096423 ≤ k) (hhi : k < 24144999)
    (hp : SixPrimes k) (hg : Erdos647Bound.Good24 (Erdos647Bound.M * k)) : False := by
  by_cases h360 : k < 23620711
  ·
    by_cases h356 : k < 23358567
    ·
      by_cases h354 : k < 23227495
      ·
        by_cases h353 : k < 23161959
        ·
          exact block_sound 23096423 65536 rules Block352.entries rules_valid Block352.bitmap Block352.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 23161959 65536 rules Block353.entries rules_valid Block353.bitmap Block353.checked k (by omega) (by omega) (by omega) hp hg
      ·
        by_cases h355 : k < 23293031
        ·
          exact block_sound 23227495 65536 rules Block354.entries rules_valid Block354.bitmap Block354.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 23293031 65536 rules Block355.entries rules_valid Block355.bitmap Block355.checked k (by omega) (by omega) (by omega) hp hg
    ·
      by_cases h358 : k < 23489639
      ·
        by_cases h357 : k < 23424103
        ·
          exact block_sound 23358567 65536 rules Block356.entries rules_valid Block356.bitmap Block356.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 23424103 65536 rules Block357.entries rules_valid Block357.bitmap Block357.checked k (by omega) (by omega) (by omega) hp hg
      ·
        by_cases h359 : k < 23555175
        ·
          exact block_sound 23489639 65536 rules Block358.entries rules_valid Block358.bitmap Block358.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 23555175 65536 rules Block359.entries rules_valid Block359.bitmap Block359.checked k (by omega) (by omega) (by omega) hp hg
  ·
    by_cases h364 : k < 23882855
    ·
      by_cases h362 : k < 23751783
      ·
        by_cases h361 : k < 23686247
        ·
          exact block_sound 23620711 65536 rules Block360.entries rules_valid Block360.bitmap Block360.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 23686247 65536 rules Block361.entries rules_valid Block361.bitmap Block361.checked k (by omega) (by omega) (by omega) hp hg
      ·
        by_cases h363 : k < 23817319
        ·
          exact block_sound 23751783 65536 rules Block362.entries rules_valid Block362.bitmap Block362.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 23817319 65536 rules Block363.entries rules_valid Block363.bitmap Block363.checked k (by omega) (by omega) (by omega) hp hg
    ·
      by_cases h366 : k < 24013927
      ·
        by_cases h365 : k < 23948391
        ·
          exact block_sound 23882855 65536 rules Block364.entries rules_valid Block364.bitmap Block364.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 23948391 65536 rules Block365.entries rules_valid Block365.bitmap Block365.checked k (by omega) (by omega) (by omega) hp hg
      ·
        by_cases h367 : k < 24079463
        ·
          exact block_sound 24013927 65536 rules Block366.entries rules_valid Block366.bitmap Block366.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 24079463 65536 rules Block367.entries rules_valid Block367.bitmap Block367.checked k (by omega) (by omega) (by omega) hp hg

end Bound3.Group022
