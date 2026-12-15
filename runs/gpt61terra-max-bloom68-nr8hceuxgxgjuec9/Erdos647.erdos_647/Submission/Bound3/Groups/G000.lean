import Submission.Bound3.Blocks.B000
import Submission.Bound3.Blocks.B001
import Submission.Bound3.Blocks.B002
import Submission.Bound3.Blocks.B003
import Submission.Bound3.Blocks.B004
import Submission.Bound3.Blocks.B005
import Submission.Bound3.Blocks.B006
import Submission.Bound3.Blocks.B007
import Submission.Bound3.Blocks.B008
import Submission.Bound3.Blocks.B009
import Submission.Bound3.Blocks.B010
import Submission.Bound3.Blocks.B011
import Submission.Bound3.Blocks.B012
import Submission.Bound3.Blocks.B013
import Submission.Bound3.Blocks.B014
import Submission.Bound3.Blocks.B015

/-! Logical assembly of checked blocks 0 through 15. -/
namespace Bound3.Group000
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem excluded (k : ℕ) (hlo : 27751 ≤ k) (hhi : k < 1076327)
    (hp : SixPrimes k) (hg : Erdos647Bound.Good24 (Erdos647Bound.M * k)) : False := by
  by_cases h008 : k < 552039
  ·
    by_cases h004 : k < 289895
    ·
      by_cases h002 : k < 158823
      ·
        by_cases h001 : k < 93287
        ·
          exact block_sound 27751 65536 rules Block000.entries rules_valid Block000.bitmap Block000.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 93287 65536 rules Block001.entries rules_valid Block001.bitmap Block001.checked k (by omega) (by omega) (by omega) hp hg
      ·
        by_cases h003 : k < 224359
        ·
          exact block_sound 158823 65536 rules Block002.entries rules_valid Block002.bitmap Block002.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 224359 65536 rules Block003.entries rules_valid Block003.bitmap Block003.checked k (by omega) (by omega) (by omega) hp hg
    ·
      by_cases h006 : k < 420967
      ·
        by_cases h005 : k < 355431
        ·
          exact block_sound 289895 65536 rules Block004.entries rules_valid Block004.bitmap Block004.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 355431 65536 rules Block005.entries rules_valid Block005.bitmap Block005.checked k (by omega) (by omega) (by omega) hp hg
      ·
        by_cases h007 : k < 486503
        ·
          exact block_sound 420967 65536 rules Block006.entries rules_valid Block006.bitmap Block006.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 486503 65536 rules Block007.entries rules_valid Block007.bitmap Block007.checked k (by omega) (by omega) (by omega) hp hg
  ·
    by_cases h012 : k < 814183
    ·
      by_cases h010 : k < 683111
      ·
        by_cases h009 : k < 617575
        ·
          exact block_sound 552039 65536 rules Block008.entries rules_valid Block008.bitmap Block008.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 617575 65536 rules Block009.entries rules_valid Block009.bitmap Block009.checked k (by omega) (by omega) (by omega) hp hg
      ·
        by_cases h011 : k < 748647
        ·
          exact block_sound 683111 65536 rules Block010.entries rules_valid Block010.bitmap Block010.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 748647 65536 rules Block011.entries rules_valid Block011.bitmap Block011.checked k (by omega) (by omega) (by omega) hp hg
    ·
      by_cases h014 : k < 945255
      ·
        by_cases h013 : k < 879719
        ·
          exact block_sound 814183 65536 rules Block012.entries rules_valid Block012.bitmap Block012.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 879719 65536 rules Block013.entries rules_valid Block013.bitmap Block013.checked k (by omega) (by omega) (by omega) hp hg
      ·
        by_cases h015 : k < 1010791
        ·
          exact block_sound 945255 65536 rules Block014.entries rules_valid Block014.bitmap Block014.checked k (by omega) (by omega) (by omega) hp hg
        ·
          exact block_sound 1010791 65536 rules Block015.entries rules_valid Block015.bitmap Block015.checked k (by omega) (by omega) (by omega) hp hg

end Bound3.Group000
