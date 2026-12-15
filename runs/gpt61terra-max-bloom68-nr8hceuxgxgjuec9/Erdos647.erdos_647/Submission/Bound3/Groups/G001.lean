import Submission.Bound3.Blocks.B016
import Submission.Bound3.Blocks.B017
import Submission.Bound3.Blocks.B018
import Submission.Bound3.Blocks.B019
import Submission.Bound3.Blocks.B020
import Submission.Bound3.Blocks.B021
import Submission.Bound3.Blocks.B022
import Submission.Bound3.Blocks.B023
import Submission.Bound3.Blocks.B024
import Submission.Bound3.Blocks.B025
import Submission.Bound3.Blocks.B026
import Submission.Bound3.Blocks.B027
import Submission.Bound3.Blocks.B028
import Submission.Bound3.Blocks.B029
import Submission.Bound3.Blocks.B030
import Submission.Bound3.Blocks.B031

/-! Logical assembly of checked blocks 16 through 31. -/
namespace Bound3.Group001
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem excluded (k : ℕ) (hlo : 1076327 ≤ k) (hhi : k < 2124903)
    (hp : SixPrimes k) (hg : Erdos647Bound.Good24 (Erdos647Bound.M * k)) : False := by
  by_cases h024 : k < 1600615
  ·
    by_cases h020 : k < 1338471
    ·
      by_cases h018 : k < 1207399
      ·
        by_cases h017 : k < 1141863
        ·
          exact block_sound 1076327 65536 rules Block016.entries rules_valid Block016.bitmap Block016.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 1141863 65536 rules Block017.entries rules_valid Block017.bitmap Block017.checked k (by omega) (by omega) (by omega) hp hg
      ·
        by_cases h019 : k < 1272935
        ·
          exact block_sound 1207399 65536 rules Block018.entries rules_valid Block018.bitmap Block018.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 1272935 65536 rules Block019.entries rules_valid Block019.bitmap Block019.checked k (by omega) (by omega) (by omega) hp hg
    ·
      by_cases h022 : k < 1469543
      ·
        by_cases h021 : k < 1404007
        ·
          exact block_sound 1338471 65536 rules Block020.entries rules_valid Block020.bitmap Block020.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 1404007 65536 rules Block021.entries rules_valid Block021.bitmap Block021.checked k (by omega) (by omega) (by omega) hp hg
      ·
        by_cases h023 : k < 1535079
        ·
          exact block_sound 1469543 65536 rules Block022.entries rules_valid Block022.bitmap Block022.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 1535079 65536 rules Block023.entries rules_valid Block023.bitmap Block023.checked k (by omega) (by omega) (by omega) hp hg
  ·
    by_cases h028 : k < 1862759
    ·
      by_cases h026 : k < 1731687
      ·
        by_cases h025 : k < 1666151
        ·
          exact block_sound 1600615 65536 rules Block024.entries rules_valid Block024.bitmap Block024.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 1666151 65536 rules Block025.entries rules_valid Block025.bitmap Block025.checked k (by omega) (by omega) (by omega) hp hg
      ·
        by_cases h027 : k < 1797223
        ·
          exact block_sound 1731687 65536 rules Block026.entries rules_valid Block026.bitmap Block026.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 1797223 65536 rules Block027.entries rules_valid Block027.bitmap Block027.checked k (by omega) (by omega) (by omega) hp hg
    ·
      by_cases h030 : k < 1993831
      ·
        by_cases h029 : k < 1928295
        ·
          exact block_sound 1862759 65536 rules Block028.entries rules_valid Block028.bitmap Block028.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 1928295 65536 rules Block029.entries rules_valid Block029.bitmap Block029.checked k (by omega) (by omega) (by omega) hp hg
      ·
        by_cases h031 : k < 2059367
        ·
          exact block_sound 1993831 65536 rules Block030.entries rules_valid Block030.bitmap Block030.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 2059367 65536 rules Block031.entries rules_valid Block031.bitmap Block031.checked k (by omega) (by omega) (by omega) hp hg

end Bound3.Group001
