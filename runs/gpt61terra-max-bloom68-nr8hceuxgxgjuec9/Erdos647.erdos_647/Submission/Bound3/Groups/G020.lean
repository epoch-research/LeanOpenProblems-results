import Submission.Bound3.Blocks.B320
import Submission.Bound3.Blocks.B321
import Submission.Bound3.Blocks.B322
import Submission.Bound3.Blocks.B323
import Submission.Bound3.Blocks.B324
import Submission.Bound3.Blocks.B325
import Submission.Bound3.Blocks.B326
import Submission.Bound3.Blocks.B327
import Submission.Bound3.Blocks.B328
import Submission.Bound3.Blocks.B329
import Submission.Bound3.Blocks.B330
import Submission.Bound3.Blocks.B331
import Submission.Bound3.Blocks.B332
import Submission.Bound3.Blocks.B333
import Submission.Bound3.Blocks.B334
import Submission.Bound3.Blocks.B335

/-! Logical assembly of checked blocks 320 through 335. -/
namespace Bound3.Group020
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem excluded (k : ℕ) (hlo : 20999271 ≤ k) (hhi : k < 22047847)
    (hp : SixPrimes k) (hg : Erdos647Bound.Good24 (Erdos647Bound.M * k)) : False := by
  by_cases h328 : k < 21523559
  ·
    by_cases h324 : k < 21261415
    ·
      by_cases h322 : k < 21130343
      ·
        by_cases h321 : k < 21064807
        ·
          exact block_sound 20999271 65536 rules Block320.entries rules_valid Block320.bitmap Block320.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 21064807 65536 rules Block321.entries rules_valid Block321.bitmap Block321.checked k (by omega) (by omega) (by omega) hp hg
      ·
        by_cases h323 : k < 21195879
        ·
          exact block_sound 21130343 65536 rules Block322.entries rules_valid Block322.bitmap Block322.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 21195879 65536 rules Block323.entries rules_valid Block323.bitmap Block323.checked k (by omega) (by omega) (by omega) hp hg
    ·
      by_cases h326 : k < 21392487
      ·
        by_cases h325 : k < 21326951
        ·
          exact block_sound 21261415 65536 rules Block324.entries rules_valid Block324.bitmap Block324.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 21326951 65536 rules Block325.entries rules_valid Block325.bitmap Block325.checked k (by omega) (by omega) (by omega) hp hg
      ·
        by_cases h327 : k < 21458023
        ·
          exact block_sound 21392487 65536 rules Block326.entries rules_valid Block326.bitmap Block326.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 21458023 65536 rules Block327.entries rules_valid Block327.bitmap Block327.checked k (by omega) (by omega) (by omega) hp hg
  ·
    by_cases h332 : k < 21785703
    ·
      by_cases h330 : k < 21654631
      ·
        by_cases h329 : k < 21589095
        ·
          exact block_sound 21523559 65536 rules Block328.entries rules_valid Block328.bitmap Block328.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 21589095 65536 rules Block329.entries rules_valid Block329.bitmap Block329.checked k (by omega) (by omega) (by omega) hp hg
      ·
        by_cases h331 : k < 21720167
        ·
          exact block_sound 21654631 65536 rules Block330.entries rules_valid Block330.bitmap Block330.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 21720167 65536 rules Block331.entries rules_valid Block331.bitmap Block331.checked k (by omega) (by omega) (by omega) hp hg
    ·
      by_cases h334 : k < 21916775
      ·
        by_cases h333 : k < 21851239
        ·
          exact block_sound 21785703 65536 rules Block332.entries rules_valid Block332.bitmap Block332.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 21851239 65536 rules Block333.entries rules_valid Block333.bitmap Block333.checked k (by omega) (by omega) (by omega) hp hg
      ·
        by_cases h335 : k < 21982311
        ·
          exact block_sound 21916775 65536 rules Block334.entries rules_valid Block334.bitmap Block334.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 21982311 65536 rules Block335.entries rules_valid Block335.bitmap Block335.checked k (by omega) (by omega) (by omega) hp hg

end Bound3.Group020
