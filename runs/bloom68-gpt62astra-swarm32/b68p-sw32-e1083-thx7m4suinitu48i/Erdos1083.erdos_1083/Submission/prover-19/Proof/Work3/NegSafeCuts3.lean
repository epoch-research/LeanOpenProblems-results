import Submission.Proof.Work3.NegSafe3
import Submission.Proof.Work.SafeCuts26

/-! # Safe masks from the scheduled endpoint packet provider

Separate from `NegSafe3` so callers with the two actual cuts do not import the
cut producer. `Safe26.cuts` constructs both cuts from the same provider.
With `Work.SafePackets24` imported, `Safe26.provider_of_schedule F ha hb hε`
is the production provider for positive budgets and loss. -/

namespace Erdos1083.NegSafe3
open NegInstance3 PolarForest32 FoldedForest

/-- Both arms have degree and rectangle coefficient two. The only smaller-radius
accounting input is the original family's `DirtyBill`. -/
theorem safe_affordable_of_provider {a b nx ny : ℕ} {F : Family a b} {ε : ℝ}
    (ha : 2 ≤ a) (hab : a ≤ b) (hε : 0 < ε) (provider : Safe26.Provider F ε)
    (bill : DirtyBill F ε) : Affordable F ε (Safe F nx ny) :=
  safe_affordable hε (Safe26.cuts (by norm_num) provider (schedulable_balanced ha hab))
    (Safe26.cuts (by norm_num) provider (schedulable_left ha hab)) bill

end Erdos1083.NegSafe3
