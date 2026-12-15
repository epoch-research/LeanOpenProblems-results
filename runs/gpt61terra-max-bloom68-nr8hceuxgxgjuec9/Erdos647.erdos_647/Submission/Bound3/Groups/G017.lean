import Submission.Bound3.Blocks.B272
import Submission.Bound3.Blocks.B273
import Submission.Bound3.Blocks.B274
import Submission.Bound3.Blocks.B275
import Submission.Bound3.Blocks.B276
import Submission.Bound3.Blocks.B277
import Submission.Bound3.Blocks.B278
import Submission.Bound3.Blocks.B279
import Submission.Bound3.Blocks.B280
import Submission.Bound3.Blocks.B281
import Submission.Bound3.Blocks.B282
import Submission.Bound3.Blocks.B283
import Submission.Bound3.Blocks.B284
import Submission.Bound3.Blocks.B285
import Submission.Bound3.Blocks.B286
import Submission.Bound3.Blocks.B287

/-! Logical assembly of checked blocks 272 through 287. -/
namespace Bound3.Group017
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem excluded (k : ℕ) (hlo : 17853543 ≤ k) (hhi : k < 18902119)
    (hp : SixPrimes k) (hg : Erdos647Bound.Good24 (Erdos647Bound.M * k)) : False := by
  by_cases h280 : k < 18377831
  ·
    by_cases h276 : k < 18115687
    ·
      by_cases h274 : k < 17984615
      ·
        by_cases h273 : k < 17919079
        ·
          exact block_sound 17853543 65536 rules Block272.entries rules_valid Block272.bitmap Block272.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 17919079 65536 rules Block273.entries rules_valid Block273.bitmap Block273.checked k (by omega) (by omega) (by omega) hp hg
      ·
        by_cases h275 : k < 18050151
        ·
          exact block_sound 17984615 65536 rules Block274.entries rules_valid Block274.bitmap Block274.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 18050151 65536 rules Block275.entries rules_valid Block275.bitmap Block275.checked k (by omega) (by omega) (by omega) hp hg
    ·
      by_cases h278 : k < 18246759
      ·
        by_cases h277 : k < 18181223
        ·
          exact block_sound 18115687 65536 rules Block276.entries rules_valid Block276.bitmap Block276.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 18181223 65536 rules Block277.entries rules_valid Block277.bitmap Block277.checked k (by omega) (by omega) (by omega) hp hg
      ·
        by_cases h279 : k < 18312295
        ·
          exact block_sound 18246759 65536 rules Block278.entries rules_valid Block278.bitmap Block278.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 18312295 65536 rules Block279.entries rules_valid Block279.bitmap Block279.checked k (by omega) (by omega) (by omega) hp hg
  ·
    by_cases h284 : k < 18639975
    ·
      by_cases h282 : k < 18508903
      ·
        by_cases h281 : k < 18443367
        ·
          exact block_sound 18377831 65536 rules Block280.entries rules_valid Block280.bitmap Block280.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 18443367 65536 rules Block281.entries rules_valid Block281.bitmap Block281.checked k (by omega) (by omega) (by omega) hp hg
      ·
        by_cases h283 : k < 18574439
        ·
          exact block_sound 18508903 65536 rules Block282.entries rules_valid Block282.bitmap Block282.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 18574439 65536 rules Block283.entries rules_valid Block283.bitmap Block283.checked k (by omega) (by omega) (by omega) hp hg
    ·
      by_cases h286 : k < 18771047
      ·
        by_cases h285 : k < 18705511
        ·
          exact block_sound 18639975 65536 rules Block284.entries rules_valid Block284.bitmap Block284.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 18705511 65536 rules Block285.entries rules_valid Block285.bitmap Block285.checked k (by omega) (by omega) (by omega) hp hg
      ·
        by_cases h287 : k < 18836583
        ·
          exact block_sound 18771047 65536 rules Block286.entries rules_valid Block286.bitmap Block286.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 18836583 65536 rules Block287.entries rules_valid Block287.bitmap Block287.checked k (by omega) (by omega) (by omega) hp hg

end Bound3.Group017
