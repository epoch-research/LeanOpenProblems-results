import Submission.UpHeavy
import Submission.UpTransfer

/-! The two-apex upper transfer for arbitrary almost-regular host graphs. -/
namespace E571

theorem forceTwoApex : ∀ (P : Pattern) (k : ℕ) (y : ℝ), 0 ≤ y → y < 1 → CUpper P y →
    RegularForcing (P.qgraph k) (1 / ((k : ℝ) + 2 - y)) := by
  intro P k y hy₀ hy hu
  exact Up.force_of_heavy P k y hy₀ hy hu
    (fun K hK j hj hL A B => Up.heavy P k K j A B hK hj hL)

end E571
