import Submission.SortedBridge
import Submission.SortedStrict

/-! Finite sorted-region quota from the geometric fixed-median and ordinary additive quotas. -/
namespace Erdos104.SortedBridge
universe u v w t
open GaugeLayer

theorem quota (K d : ℕ) (fix : ∀s, ∃N, FixedQuota.{u,v,w,t} K s N)
    (tag : ∀s, ∃U, TaggedQuota.{u,v,w,t} s U) : ∃T, Diagram.FiniteSortedQuota.{u,v,w,t} K d T := by
  apply finite K d (SortedStrict.m (K+1) (d+1)) (StrictSpokes.nextSize (K+1) (2*(d+1))) fix tag
  intro L Γ I E _ _ _ _ _ D v N U
  exact SortedStrict.count D v (Nat.succ_pos K) (Nat.succ_pos d)

end Erdos104.SortedBridge
