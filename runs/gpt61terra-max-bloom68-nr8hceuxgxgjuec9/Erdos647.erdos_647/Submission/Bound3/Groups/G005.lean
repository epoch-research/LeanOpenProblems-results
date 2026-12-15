import Submission.Bound3.Blocks.B080
import Submission.Bound3.Blocks.B081
import Submission.Bound3.Blocks.B082
import Submission.Bound3.Blocks.B083
import Submission.Bound3.Blocks.B084
import Submission.Bound3.Blocks.B085
import Submission.Bound3.Blocks.B086
import Submission.Bound3.Blocks.B087
import Submission.Bound3.Blocks.B088
import Submission.Bound3.Blocks.B089
import Submission.Bound3.Blocks.B090
import Submission.Bound3.Blocks.B091
import Submission.Bound3.Blocks.B092
import Submission.Bound3.Blocks.B093
import Submission.Bound3.Blocks.B094
import Submission.Bound3.Blocks.B095

/-! Logical assembly of checked blocks 80 through 95. -/
namespace Bound3.Group005
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem excluded (k : ℕ) (hlo : 5270631 ≤ k) (hhi : k < 6319207)
    (hp : SixPrimes k) (hg : Erdos647Bound.Good24 (Erdos647Bound.M * k)) : False := by
  by_cases h088 : k < 5794919
  ·
    by_cases h084 : k < 5532775
    ·
      by_cases h082 : k < 5401703
      ·
        by_cases h081 : k < 5336167
        ·
          exact block_sound 5270631 65536 rules Block080.entries rules_valid Block080.bitmap Block080.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 5336167 65536 rules Block081.entries rules_valid Block081.bitmap Block081.checked k (by omega) (by omega) (by omega) hp hg
      ·
        by_cases h083 : k < 5467239
        ·
          exact block_sound 5401703 65536 rules Block082.entries rules_valid Block082.bitmap Block082.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 5467239 65536 rules Block083.entries rules_valid Block083.bitmap Block083.checked k (by omega) (by omega) (by omega) hp hg
    ·
      by_cases h086 : k < 5663847
      ·
        by_cases h085 : k < 5598311
        ·
          exact block_sound 5532775 65536 rules Block084.entries rules_valid Block084.bitmap Block084.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 5598311 65536 rules Block085.entries rules_valid Block085.bitmap Block085.checked k (by omega) (by omega) (by omega) hp hg
      ·
        by_cases h087 : k < 5729383
        ·
          exact block_sound 5663847 65536 rules Block086.entries rules_valid Block086.bitmap Block086.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 5729383 65536 rules Block087.entries rules_valid Block087.bitmap Block087.checked k (by omega) (by omega) (by omega) hp hg
  ·
    by_cases h092 : k < 6057063
    ·
      by_cases h090 : k < 5925991
      ·
        by_cases h089 : k < 5860455
        ·
          exact block_sound 5794919 65536 rules Block088.entries rules_valid Block088.bitmap Block088.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 5860455 65536 rules Block089.entries rules_valid Block089.bitmap Block089.checked k (by omega) (by omega) (by omega) hp hg
      ·
        by_cases h091 : k < 5991527
        ·
          exact block_sound 5925991 65536 rules Block090.entries rules_valid Block090.bitmap Block090.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 5991527 65536 rules Block091.entries rules_valid Block091.bitmap Block091.checked k (by omega) (by omega) (by omega) hp hg
    ·
      by_cases h094 : k < 6188135
      ·
        by_cases h093 : k < 6122599
        ·
          exact block_sound 6057063 65536 rules Block092.entries rules_valid Block092.bitmap Block092.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 6122599 65536 rules Block093.entries rules_valid Block093.bitmap Block093.checked k (by omega) (by omega) (by omega) hp hg
      ·
        by_cases h095 : k < 6253671
        ·
          exact block_sound 6188135 65536 rules Block094.entries rules_valid Block094.bitmap Block094.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 6253671 65536 rules Block095.entries rules_valid Block095.bitmap Block095.checked k (by omega) (by omega) (by omega) hp hg

end Bound3.Group005
