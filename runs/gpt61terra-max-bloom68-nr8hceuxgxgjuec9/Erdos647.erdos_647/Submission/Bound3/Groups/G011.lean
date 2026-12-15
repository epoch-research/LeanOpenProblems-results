import Submission.Bound3.Blocks.B176
import Submission.Bound3.Blocks.B177
import Submission.Bound3.Blocks.B178
import Submission.Bound3.Blocks.B179
import Submission.Bound3.Blocks.B180
import Submission.Bound3.Blocks.B181
import Submission.Bound3.Blocks.B182
import Submission.Bound3.Blocks.B183
import Submission.Bound3.Blocks.B184
import Submission.Bound3.Blocks.B185
import Submission.Bound3.Blocks.B186
import Submission.Bound3.Blocks.B187
import Submission.Bound3.Blocks.B188
import Submission.Bound3.Blocks.B189
import Submission.Bound3.Blocks.B190
import Submission.Bound3.Blocks.B191

/-! Logical assembly of checked blocks 176 through 191. -/
namespace Bound3.Group011
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem excluded (k : ℕ) (hlo : 11562087 ≤ k) (hhi : k < 12610663)
    (hp : SixPrimes k) (hg : Erdos647Bound.Good24 (Erdos647Bound.M * k)) : False := by
  by_cases h184 : k < 12086375
  ·
    by_cases h180 : k < 11824231
    ·
      by_cases h178 : k < 11693159
      ·
        by_cases h177 : k < 11627623
        ·
          exact block_sound 11562087 65536 rules Block176.entries rules_valid Block176.bitmap Block176.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 11627623 65536 rules Block177.entries rules_valid Block177.bitmap Block177.checked k (by omega) (by omega) (by omega) hp hg
      ·
        by_cases h179 : k < 11758695
        ·
          exact block_sound 11693159 65536 rules Block178.entries rules_valid Block178.bitmap Block178.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 11758695 65536 rules Block179.entries rules_valid Block179.bitmap Block179.checked k (by omega) (by omega) (by omega) hp hg
    ·
      by_cases h182 : k < 11955303
      ·
        by_cases h181 : k < 11889767
        ·
          exact block_sound 11824231 65536 rules Block180.entries rules_valid Block180.bitmap Block180.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 11889767 65536 rules Block181.entries rules_valid Block181.bitmap Block181.checked k (by omega) (by omega) (by omega) hp hg
      ·
        by_cases h183 : k < 12020839
        ·
          exact block_sound 11955303 65536 rules Block182.entries rules_valid Block182.bitmap Block182.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 12020839 65536 rules Block183.entries rules_valid Block183.bitmap Block183.checked k (by omega) (by omega) (by omega) hp hg
  ·
    by_cases h188 : k < 12348519
    ·
      by_cases h186 : k < 12217447
      ·
        by_cases h185 : k < 12151911
        ·
          exact block_sound 12086375 65536 rules Block184.entries rules_valid Block184.bitmap Block184.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 12151911 65536 rules Block185.entries rules_valid Block185.bitmap Block185.checked k (by omega) (by omega) (by omega) hp hg
      ·
        by_cases h187 : k < 12282983
        ·
          exact block_sound 12217447 65536 rules Block186.entries rules_valid Block186.bitmap Block186.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 12282983 65536 rules Block187.entries rules_valid Block187.bitmap Block187.checked k (by omega) (by omega) (by omega) hp hg
    ·
      by_cases h190 : k < 12479591
      ·
        by_cases h189 : k < 12414055
        ·
          exact block_sound 12348519 65536 rules Block188.entries rules_valid Block188.bitmap Block188.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 12414055 65536 rules Block189.entries rules_valid Block189.bitmap Block189.checked k (by omega) (by omega) (by omega) hp hg
      ·
        by_cases h191 : k < 12545127
        ·
          exact block_sound 12479591 65536 rules Block190.entries rules_valid Block190.bitmap Block190.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 12545127 65536 rules Block191.entries rules_valid Block191.bitmap Block191.checked k (by omega) (by omega) (by omega) hp hg

end Bound3.Group011
