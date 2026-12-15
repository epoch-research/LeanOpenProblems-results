import Submission.Local
import Submission.Route
import Submission.XLayout
import Submission.XCommon
import Submission.XPull
import Submission.XLeaf
import Submission.XGap
import Submission.XPocket
import Submission.XShell

namespace E970.Tree

theorem shell_bound : Shell :=
  shell prime_bands common (pocket local_gain pullback leaf_geometry leaf_gap)

end E970.Tree
