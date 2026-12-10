import Submission.HNCat.NoC4
import Submission.HNCat.Seams

namespace HNCat.NoC4

/-- The actual link graph at every center has no copy of the four-cycle. -/
theorem linkGraph_free (M : OpenModel) (z : ℂ) :
    (SimpleGraph.cycleGraph 4).Free (Seams.linkGraph M z) :=
  free M z (Seams.linkGraph M z) (fun h => h)

end HNCat.NoC4
