import Submission.Bound3.Blocks.B032
import Submission.Bound3.Blocks.B033
import Submission.Bound3.Blocks.B034
import Submission.Bound3.Blocks.B035
import Submission.Bound3.Blocks.B036
import Submission.Bound3.Blocks.B037
import Submission.Bound3.Blocks.B038
import Submission.Bound3.Blocks.B039
import Submission.Bound3.Blocks.B040
import Submission.Bound3.Blocks.B041
import Submission.Bound3.Blocks.B042
import Submission.Bound3.Blocks.B043
import Submission.Bound3.Blocks.B044
import Submission.Bound3.Blocks.B045
import Submission.Bound3.Blocks.B046
import Submission.Bound3.Blocks.B047

/-! Logical assembly of checked blocks 32 through 47. -/
namespace Bound3.Group002
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem excluded (k : ℕ) (hlo : 2124903 ≤ k) (hhi : k < 3173479)
    (hp : SixPrimes k) (hg : Erdos647Bound.Good24 (Erdos647Bound.M * k)) : False := by
  by_cases h040 : k < 2649191
  ·
    by_cases h036 : k < 2387047
    ·
      by_cases h034 : k < 2255975
      ·
        by_cases h033 : k < 2190439
        ·
          exact block_sound 2124903 65536 rules Block032.entries rules_valid Block032.bitmap Block032.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 2190439 65536 rules Block033.entries rules_valid Block033.bitmap Block033.checked k (by omega) (by omega) (by omega) hp hg
      ·
        by_cases h035 : k < 2321511
        ·
          exact block_sound 2255975 65536 rules Block034.entries rules_valid Block034.bitmap Block034.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 2321511 65536 rules Block035.entries rules_valid Block035.bitmap Block035.checked k (by omega) (by omega) (by omega) hp hg
    ·
      by_cases h038 : k < 2518119
      ·
        by_cases h037 : k < 2452583
        ·
          exact block_sound 2387047 65536 rules Block036.entries rules_valid Block036.bitmap Block036.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 2452583 65536 rules Block037.entries rules_valid Block037.bitmap Block037.checked k (by omega) (by omega) (by omega) hp hg
      ·
        by_cases h039 : k < 2583655
        ·
          exact block_sound 2518119 65536 rules Block038.entries rules_valid Block038.bitmap Block038.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 2583655 65536 rules Block039.entries rules_valid Block039.bitmap Block039.checked k (by omega) (by omega) (by omega) hp hg
  ·
    by_cases h044 : k < 2911335
    ·
      by_cases h042 : k < 2780263
      ·
        by_cases h041 : k < 2714727
        ·
          exact block_sound 2649191 65536 rules Block040.entries rules_valid Block040.bitmap Block040.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 2714727 65536 rules Block041.entries rules_valid Block041.bitmap Block041.checked k (by omega) (by omega) (by omega) hp hg
      ·
        by_cases h043 : k < 2845799
        ·
          exact block_sound 2780263 65536 rules Block042.entries rules_valid Block042.bitmap Block042.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 2845799 65536 rules Block043.entries rules_valid Block043.bitmap Block043.checked k (by omega) (by omega) (by omega) hp hg
    ·
      by_cases h046 : k < 3042407
      ·
        by_cases h045 : k < 2976871
        ·
          exact block_sound 2911335 65536 rules Block044.entries rules_valid Block044.bitmap Block044.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 2976871 65536 rules Block045.entries rules_valid Block045.bitmap Block045.checked k (by omega) (by omega) (by omega) hp hg
      ·
        by_cases h047 : k < 3107943
        ·
          exact block_sound 3042407 65536 rules Block046.entries rules_valid Block046.bitmap Block046.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 3107943 65536 rules Block047.entries rules_valid Block047.bitmap Block047.checked k (by omega) (by omega) (by omega) hp hg

end Bound3.Group002
