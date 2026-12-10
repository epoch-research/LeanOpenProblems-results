import Submission.InitialMixed
import Submission.HeightTowerLaw
import Submission.TowerTerminal

open Erdos104 Filter

theorem Erdos104.limit_of_ports
    (one : ∀ d C : ℕ, ∀ᶠ n : ℕ in atTop, ∃ m : ℕ, C * m ≤ n ^ 2 ∧ StarSupport.OneRole ℝ d n m)
    (red : MixedFromRedraw.PinnedRedrawBound) : DenseWitness.Limit := by
  by_contra h
  obtain ⟨R, ⟨T⟩⟩ := InitialMixed.of_not_limit h red
  obtain ⟨H, hH⟩ := SlowTower.first_slow T.lift.w T.pencil T.seq R.p.κ_pos R.p.a_pos
    (by unfold InitialTower.pinCount; omega) (InitialTower.pinCount_room R) one
  obtain ⟨A, hA⟩ := HeightPurify15.allSlow red T.lift.w T.pencil T.seq R.p.a_pos hH
  exact TowerTerminal.no_all_slow T.lift.w T.pencil T.seq R.p.a_pos one A _ hA
