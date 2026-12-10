import Submission.EGCost
import Submission.EGOrient
import Submission.EGRematch
import Submission.EGSplit

/-! Linear bound for bipartite cycle and edge partitions. -/
namespace EG

theorem bipartite_bound : BipartiteBound := by
  apply bipartite_of_even
  intro V E hv he A hA
  obtain ⟨o, ho⟩ := orient_exists V E hv he A hA
  obtain ⟨f, hf, hd⟩ := rematch V E hv o ho
  exact (cost_of_succ V E hv A hA o f hf).mono hd

end EG
