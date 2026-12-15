import Submission.Bound3.Blocks.B096
import Submission.Bound3.Blocks.B097
import Submission.Bound3.Blocks.B098
import Submission.Bound3.Blocks.B099
import Submission.Bound3.Blocks.B100
import Submission.Bound3.Blocks.B101
import Submission.Bound3.Blocks.B102
import Submission.Bound3.Blocks.B103
import Submission.Bound3.Blocks.B104
import Submission.Bound3.Blocks.B105
import Submission.Bound3.Blocks.B106
import Submission.Bound3.Blocks.B107
import Submission.Bound3.Blocks.B108
import Submission.Bound3.Blocks.B109
import Submission.Bound3.Blocks.B110
import Submission.Bound3.Blocks.B111

/-! Logical assembly of checked blocks 96 through 111. -/
namespace Bound3.Group006
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem excluded (k : ℕ) (hlo : 6319207 ≤ k) (hhi : k < 7367783)
    (hp : SixPrimes k) (hg : Erdos647Bound.Good24 (Erdos647Bound.M * k)) : False := by
  by_cases h104 : k < 6843495
  ·
    by_cases h100 : k < 6581351
    ·
      by_cases h098 : k < 6450279
      ·
        by_cases h097 : k < 6384743
        ·
          exact block_sound 6319207 65536 rules Block096.entries rules_valid Block096.bitmap Block096.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 6384743 65536 rules Block097.entries rules_valid Block097.bitmap Block097.checked k (by omega) (by omega) (by omega) hp hg
      ·
        by_cases h099 : k < 6515815
        ·
          exact block_sound 6450279 65536 rules Block098.entries rules_valid Block098.bitmap Block098.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 6515815 65536 rules Block099.entries rules_valid Block099.bitmap Block099.checked k (by omega) (by omega) (by omega) hp hg
    ·
      by_cases h102 : k < 6712423
      ·
        by_cases h101 : k < 6646887
        ·
          exact block_sound 6581351 65536 rules Block100.entries rules_valid Block100.bitmap Block100.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 6646887 65536 rules Block101.entries rules_valid Block101.bitmap Block101.checked k (by omega) (by omega) (by omega) hp hg
      ·
        by_cases h103 : k < 6777959
        ·
          exact block_sound 6712423 65536 rules Block102.entries rules_valid Block102.bitmap Block102.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 6777959 65536 rules Block103.entries rules_valid Block103.bitmap Block103.checked k (by omega) (by omega) (by omega) hp hg
  ·
    by_cases h108 : k < 7105639
    ·
      by_cases h106 : k < 6974567
      ·
        by_cases h105 : k < 6909031
        ·
          exact block_sound 6843495 65536 rules Block104.entries rules_valid Block104.bitmap Block104.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 6909031 65536 rules Block105.entries rules_valid Block105.bitmap Block105.checked k (by omega) (by omega) (by omega) hp hg
      ·
        by_cases h107 : k < 7040103
        ·
          exact block_sound 6974567 65536 rules Block106.entries rules_valid Block106.bitmap Block106.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 7040103 65536 rules Block107.entries rules_valid Block107.bitmap Block107.checked k (by omega) (by omega) (by omega) hp hg
    ·
      by_cases h110 : k < 7236711
      ·
        by_cases h109 : k < 7171175
        ·
          exact block_sound 7105639 65536 rules Block108.entries rules_valid Block108.bitmap Block108.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 7171175 65536 rules Block109.entries rules_valid Block109.bitmap Block109.checked k (by omega) (by omega) (by omega) hp hg
      ·
        by_cases h111 : k < 7302247
        ·
          exact block_sound 7236711 65536 rules Block110.entries rules_valid Block110.bitmap Block110.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 7302247 65536 rules Block111.entries rules_valid Block111.bitmap Block111.checked k (by omega) (by omega) (by omega) hp hg

end Bound3.Group006
