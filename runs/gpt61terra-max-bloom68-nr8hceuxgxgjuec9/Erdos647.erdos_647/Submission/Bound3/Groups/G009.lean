import Submission.Bound3.Blocks.B144
import Submission.Bound3.Blocks.B145
import Submission.Bound3.Blocks.B146
import Submission.Bound3.Blocks.B147
import Submission.Bound3.Blocks.B148
import Submission.Bound3.Blocks.B149
import Submission.Bound3.Blocks.B150
import Submission.Bound3.Blocks.B151
import Submission.Bound3.Blocks.B152
import Submission.Bound3.Blocks.B153
import Submission.Bound3.Blocks.B154
import Submission.Bound3.Blocks.B155
import Submission.Bound3.Blocks.B156
import Submission.Bound3.Blocks.B157
import Submission.Bound3.Blocks.B158
import Submission.Bound3.Blocks.B159

/-! Logical assembly of checked blocks 144 through 159. -/
namespace Bound3.Group009
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem excluded (k : ℕ) (hlo : 9464935 ≤ k) (hhi : k < 10513511)
    (hp : SixPrimes k) (hg : Erdos647Bound.Good24 (Erdos647Bound.M * k)) : False := by
  by_cases h152 : k < 9989223
  ·
    by_cases h148 : k < 9727079
    ·
      by_cases h146 : k < 9596007
      ·
        by_cases h145 : k < 9530471
        ·
          exact block_sound 9464935 65536 rules Block144.entries rules_valid Block144.bitmap Block144.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 9530471 65536 rules Block145.entries rules_valid Block145.bitmap Block145.checked k (by omega) (by omega) (by omega) hp hg
      ·
        by_cases h147 : k < 9661543
        ·
          exact block_sound 9596007 65536 rules Block146.entries rules_valid Block146.bitmap Block146.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 9661543 65536 rules Block147.entries rules_valid Block147.bitmap Block147.checked k (by omega) (by omega) (by omega) hp hg
    ·
      by_cases h150 : k < 9858151
      ·
        by_cases h149 : k < 9792615
        ·
          exact block_sound 9727079 65536 rules Block148.entries rules_valid Block148.bitmap Block148.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 9792615 65536 rules Block149.entries rules_valid Block149.bitmap Block149.checked k (by omega) (by omega) (by omega) hp hg
      ·
        by_cases h151 : k < 9923687
        ·
          exact block_sound 9858151 65536 rules Block150.entries rules_valid Block150.bitmap Block150.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 9923687 65536 rules Block151.entries rules_valid Block151.bitmap Block151.checked k (by omega) (by omega) (by omega) hp hg
  ·
    by_cases h156 : k < 10251367
    ·
      by_cases h154 : k < 10120295
      ·
        by_cases h153 : k < 10054759
        ·
          exact block_sound 9989223 65536 rules Block152.entries rules_valid Block152.bitmap Block152.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 10054759 65536 rules Block153.entries rules_valid Block153.bitmap Block153.checked k (by omega) (by omega) (by omega) hp hg
      ·
        by_cases h155 : k < 10185831
        ·
          exact block_sound 10120295 65536 rules Block154.entries rules_valid Block154.bitmap Block154.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 10185831 65536 rules Block155.entries rules_valid Block155.bitmap Block155.checked k (by omega) (by omega) (by omega) hp hg
    ·
      by_cases h158 : k < 10382439
      ·
        by_cases h157 : k < 10316903
        ·
          exact block_sound 10251367 65536 rules Block156.entries rules_valid Block156.bitmap Block156.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 10316903 65536 rules Block157.entries rules_valid Block157.bitmap Block157.checked k (by omega) (by omega) (by omega) hp hg
      ·
        by_cases h159 : k < 10447975
        ·
          exact block_sound 10382439 65536 rules Block158.entries rules_valid Block158.bitmap Block158.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 10447975 65536 rules Block159.entries rules_valid Block159.bitmap Block159.checked k (by omega) (by omega) (by omega) hp hg

end Bound3.Group009
