import Submission.Design
import Submission.RemoteGeomGuarded
import Submission.RemoteGeomScale
import Submission.FarAbsorb

/-! # Local row bounds and far budgets for the scheduled design -/

namespace Erdos66.Assembly.Design
open Geom.Remote Schedule

variable {E r : ℕ → ℕ} {charge : ℕ → ℕ → ℕ → ℕ → ℕ → ℝ} (W : Design E r charge)

/-- The guarded cell bounds apply at the exact layout and scales of the design. -/
theorem far_localBounds : LocalBounds W.lay (singleU W.S.p W.S.R) (pairV W.S.R) four :=
  GuardedCell.remote_localBounds W.fam W.S.start Ladder.topEnd (W.S.occ 32)

/-- Charging the far budget in column zero pays it at every stage, including startup. -/
theorem far_budget (h : ∀ t K h R, (Far.budget t : ℝ) ≤ charge t K h R 0) (j : ℕ) :
    Far.budget (W.S.k j) ≤ j + W.S.A := by
  let cost (t m : ℕ) := charge t (2 ^ W.a t) (W.h t) (tierReserve W.a r t) m
  have h0 : (Far.budget (W.S.k j) : ℝ) ≤ cost (W.S.k j) 0 := h _ _ _ _
  calc
    Far.budget (W.S.k j) ≤ tableBudget cost (W.S.k j) :=
      Nat.cast_le.mp (h0.trans (tableBudget_spec (Nat.le_succ _) (Nat.zero_le _)))
    _ ≤ j + W.S.A := (Nat.le_add_left _ _).trans (W.S.money j)

end Erdos66.Assembly.Design
