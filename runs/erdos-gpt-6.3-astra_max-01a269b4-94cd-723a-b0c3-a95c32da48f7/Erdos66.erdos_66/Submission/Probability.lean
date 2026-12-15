import Submission.Bipartite
import Submission.Decouple

/-! Concentration of a weighted count under independent vertex sampling. -/

namespace Erdos66

theorem graph_tail : GraphTail := graph_of_bip Law.resampling bip_tail

end Erdos66
