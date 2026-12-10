import Submission.Erdos713.Reduce
import Submission.Erdos713.FineGoal

namespace Erdos713.BoolNet

theorem no_pure_of_rich {k : ℕ} (hk : 5 ≤ k) (h : ForceRich test k) : ¬ AllPure :=
  false_of_middle _ (clean_of_forcing hk h) (fun hK hδ _ => reduce_checked hK hδ)

end Erdos713.BoolNet
