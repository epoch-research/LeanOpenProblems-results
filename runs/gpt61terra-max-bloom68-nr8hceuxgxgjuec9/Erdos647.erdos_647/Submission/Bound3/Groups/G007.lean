import Submission.Bound3.Blocks.B112
import Submission.Bound3.Blocks.B113
import Submission.Bound3.Blocks.B114
import Submission.Bound3.Blocks.B115
import Submission.Bound3.Blocks.B116
import Submission.Bound3.Blocks.B117
import Submission.Bound3.Blocks.B118
import Submission.Bound3.Blocks.B119
import Submission.Bound3.Blocks.B120
import Submission.Bound3.Blocks.B121
import Submission.Bound3.Blocks.B122
import Submission.Bound3.Blocks.B123
import Submission.Bound3.Blocks.B124
import Submission.Bound3.Blocks.B125
import Submission.Bound3.Blocks.B126
import Submission.Bound3.Blocks.B127

/-! Logical assembly of checked blocks 112 through 127. -/
namespace Bound3.Group007
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem excluded (k : ℕ) (hlo : 7367783 ≤ k) (hhi : k < 8416359)
    (hp : SixPrimes k) (hg : Erdos647Bound.Good24 (Erdos647Bound.M * k)) : False := by
  by_cases h120 : k < 7892071
  ·
    by_cases h116 : k < 7629927
    ·
      by_cases h114 : k < 7498855
      ·
        by_cases h113 : k < 7433319
        ·
          exact block_sound 7367783 65536 rules Block112.entries rules_valid Block112.bitmap Block112.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 7433319 65536 rules Block113.entries rules_valid Block113.bitmap Block113.checked k (by omega) (by omega) (by omega) hp hg
      ·
        by_cases h115 : k < 7564391
        ·
          exact block_sound 7498855 65536 rules Block114.entries rules_valid Block114.bitmap Block114.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 7564391 65536 rules Block115.entries rules_valid Block115.bitmap Block115.checked k (by omega) (by omega) (by omega) hp hg
    ·
      by_cases h118 : k < 7760999
      ·
        by_cases h117 : k < 7695463
        ·
          exact block_sound 7629927 65536 rules Block116.entries rules_valid Block116.bitmap Block116.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 7695463 65536 rules Block117.entries rules_valid Block117.bitmap Block117.checked k (by omega) (by omega) (by omega) hp hg
      ·
        by_cases h119 : k < 7826535
        ·
          exact block_sound 7760999 65536 rules Block118.entries rules_valid Block118.bitmap Block118.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 7826535 65536 rules Block119.entries rules_valid Block119.bitmap Block119.checked k (by omega) (by omega) (by omega) hp hg
  ·
    by_cases h124 : k < 8154215
    ·
      by_cases h122 : k < 8023143
      ·
        by_cases h121 : k < 7957607
        ·
          exact block_sound 7892071 65536 rules Block120.entries rules_valid Block120.bitmap Block120.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 7957607 65536 rules Block121.entries rules_valid Block121.bitmap Block121.checked k (by omega) (by omega) (by omega) hp hg
      ·
        by_cases h123 : k < 8088679
        ·
          exact block_sound 8023143 65536 rules Block122.entries rules_valid Block122.bitmap Block122.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 8088679 65536 rules Block123.entries rules_valid Block123.bitmap Block123.checked k (by omega) (by omega) (by omega) hp hg
    ·
      by_cases h126 : k < 8285287
      ·
        by_cases h125 : k < 8219751
        ·
          exact block_sound 8154215 65536 rules Block124.entries rules_valid Block124.bitmap Block124.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 8219751 65536 rules Block125.entries rules_valid Block125.bitmap Block125.checked k (by omega) (by omega) (by omega) hp hg
      ·
        by_cases h127 : k < 8350823
        ·
          exact block_sound 8285287 65536 rules Block126.entries rules_valid Block126.bitmap Block126.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 8350823 65536 rules Block127.entries rules_valid Block127.bitmap Block127.checked k (by omega) (by omega) (by omega) hp hg

end Bound3.Group007
