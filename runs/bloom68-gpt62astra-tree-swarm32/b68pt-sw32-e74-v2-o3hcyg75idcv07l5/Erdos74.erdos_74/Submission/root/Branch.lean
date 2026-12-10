import Submission.BranchBase
import Submission.Small

/-! Combining the small witnesses for individual deletions with the branching argument. -/

open SimpleGraph

namespace E74

/-- Size threshold for testing `k`-edge repairability on a neighborhood. -/
def bound (k r : ℕ) : ℕ := branchBound smallBound k r

theorem local_repair {V : Type*} [Fintype V] (G : SimpleGraph V) (k r : ℕ)
    (hsmall : ∀ W : Finset V, W.card ≤ bound k r → Repair G W k)
    (S : Finset V) (hS : S.card ≤ 2*(k+1)) : Repair G (ball G S r) k :=
  local_repair_of_cap smallBound G k r hsmall S hS (small_of_not_patch G S r)

end E74
