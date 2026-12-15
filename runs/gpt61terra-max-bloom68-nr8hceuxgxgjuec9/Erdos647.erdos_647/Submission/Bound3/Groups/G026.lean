import Submission.Bound3.Blocks.B416
import Submission.Bound3.Blocks.B417
import Submission.Bound3.Blocks.B418
import Submission.Bound3.Blocks.B419
import Submission.Bound3.Blocks.B420
import Submission.Bound3.Blocks.B421
import Submission.Bound3.Blocks.B422
import Submission.Bound3.Blocks.B423

/-! Logical assembly of checked blocks 416 through 423. -/
namespace Bound3.Group026
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem excluded (k : ℕ) (hlo : 27290727 ≤ k) (hhi : k < 27815015)
    (hp : SixPrimes k) (hg : Erdos647Bound.Good24 (Erdos647Bound.M * k)) : False := by
  by_cases h420 : k < 27552871
  ·
    by_cases h418 : k < 27421799
    ·
      by_cases h417 : k < 27356263
      ·
        exact block_sound 27290727 65536 rules Block416.entries rules_valid Block416.bitmap Block416.checked k (by omega) (by omega) (by omega) hp hg
      ·
        exact block_sound 27356263 65536 rules Block417.entries rules_valid Block417.bitmap Block417.checked k (by omega) (by omega) (by omega) hp hg
    ·
      by_cases h419 : k < 27487335
      ·
        exact block_sound 27421799 65536 rules Block418.entries rules_valid Block418.bitmap Block418.checked k (by omega) (by omega) (by omega) hp hg
      ·
        exact block_sound 27487335 65536 rules Block419.entries rules_valid Block419.bitmap Block419.checked k (by omega) (by omega) (by omega) hp hg
  ·
    by_cases h422 : k < 27683943
    ·
      by_cases h421 : k < 27618407
      ·
        exact block_sound 27552871 65536 rules Block420.entries rules_valid Block420.bitmap Block420.checked k (by omega) (by omega) (by omega) hp hg
      ·
        exact block_sound 27618407 65536 rules Block421.entries rules_valid Block421.bitmap Block421.checked k (by omega) (by omega) (by omega) hp hg
    ·
      by_cases h423 : k < 27749479
      ·
        exact block_sound 27683943 65536 rules Block422.entries rules_valid Block422.bitmap Block422.checked k (by omega) (by omega) (by omega) hp hg
      ·
        exact block_sound 27749479 65536 rules Block423.entries rules_valid Block423.bitmap Block423.checked k (by omega) (by omega) (by omega) hp hg

end Bound3.Group026
