import Submission.HN.ResearchDense4.RepairSurgery
import Submission.HN.ResearchDense4.Neighborhoods
import Submission.HN.ResearchDense4.RepairLeaf

/-! Both external inputs to the simultaneous surgery are available. -/
namespace HN4

/-- There is no regular dense proper five-name chart of the plane. -/
theorem no_chart : ¬ Nonempty Chart :=
  no_chart_of_surgery (@disjoint_neighborhoods) (fun C p => C.repairable_fourfold (p := p))

end HN4
