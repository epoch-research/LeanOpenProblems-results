import Submission.Proof.Work.SafeCuts26
import Submission.Proof.Work.SafePackets24

/-! # Ordinary endpoint cuts from the actual scheduled cutter -/

namespace Erdos1083.Safe26
open PolarForest32

/-- Safe strata admit forest cuts under the hereditary numerical schedule condition.
The endpoint packets come from the scheduled two-pass theorem, not from a caller. -/
theorem ordinaryCuts {a b nx ny D hx hy : ℕ} {F : Family a b} {ε A : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hε : 0 < ε) (hA : 0 ≤ A)
    (sched : Schedulable a b hx hy) : Cuts (strata F nx ny D hx hy A ε) ε :=
  cuts hA (provider_of_schedule F ha hb hε) sched

end Erdos1083.Safe26
