import Submission.DenseInputs
import Submission.DenseSeed

/-! # Preparing a dense seed for elimination -/

namespace Erdos184.DenseInputs
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem ofWitness {M : ℕ} (w : DenseSeed.Witness G M 100 2002 64) :
    Bounds G w.core w.grey w.s w.A M := by
  have ha : 64 ≤ w.A := (Nat.le_add_right 64 _).trans w.log_bound
  have room : DenseBudget.Room (Fintype.card V) w.A :=
    ⟨ha, (Nat.pow_le_pow_right (show 0<w.A by omega) (by decide : 100≤2002)).trans w.room⟩
  exact prepare G room w.strength w.size_bound w.grey_bound w.exposure
end Erdos184.DenseInputs
