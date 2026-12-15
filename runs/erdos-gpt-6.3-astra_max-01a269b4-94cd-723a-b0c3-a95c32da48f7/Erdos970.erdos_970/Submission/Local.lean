import Submission.Incidence
import Submission.RSWidth
import Submission.RSSwitch
import Submission.RSHit
import Submission.RSSift
import Submission.RSSmall
import Submission.RLUnit
import Submission.RLMatch
import Submission.RLFlat
import Submission.RLChange
import Submission.RLVar
import Submission.RLDetect
import Submission.RLFinal

/-!
# A local improvement in the interval sieve

In the rational case we switch the prime and the cofactor at small heights;
at large heights we use the variance of a sieve polynomial. The reduction
to the rational case is `local_of_rat` in `Submission.Incidence`.
-/

namespace E970
open RatCol

theorem rational_columns : RatBound :=
  rat_bound (small_case weighted_width (small_inner hit_estimate local_dens) switching)
    (variance matching (uniform unit_diff flat shift_flat)) (detect matching)

theorem local_gain : LocalGain := local_of_rat rational_columns

end E970
