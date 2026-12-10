import Submission.Upper.BounceStep

/-! # General path-length induction at maximum-degree scale

The only local estimates assumed are the raw two-path bound, the raw
three-path bound when `k` is even and at least four, and the length-`k`
relation estimates on supports of lengths three through `k`.
-/

namespace Erdos571.Local
open SimpleGraph

/-- Recover all raw-rich path bounds through `k`. This applies in particular
to every finite forbidden graph `H`; the induction does not use finiteness
of its vertex type. There is no almost-regularity or minimum-degree input. -/
theorem few_of_fewSupport {W : Type} (H : SimpleGraph W) {k : ℕ} (hk : 2 ≤ k)
    (two : Few H 2) (three : Even k → 4 ≤ k → Few H 3)
    (support : ∀ h, 3 ≤ h → h ≤ k → FewSupport H h k) :
    ∀ j, 2 ≤ j → j ≤ k → Few H j := by
  rcases hk.eq_or_lt with rfl | hk
  · intro j hj hj'
    rwa [show j = 2 by omega]
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj hjk
    cases j with
    | zero => omega
    | succ m =>
      by_cases base : m+1 = 2
      · rwa [base]
      have prev (d : ℕ) (hd : 2 ≤ d) (hlt : d < m+1) : Few H d := ih d hlt hd (by omega)
      let t := (k-(m+1))/2
      by_cases parity : (k-(m+1))%2 = 0
      · have len : m+1+2*t = k := by dsimp [t]; omega
        exact Bounce.few_step (by omega) (Or.inl ⟨rfl,len⟩) prev (support (m+1) (by omega) hjk)
      · have len : m+1+2*t+1 = k := by dsimp [t]; omega
        by_cases low : m+1 = 3
        · rw [low]
          exact three ⟨t+2,by omega⟩ (by omega)
        · exact Bounce.few_step (by omega) (Or.inr ⟨rfl,len⟩) prev (support m (by omega) (by omega))

end Erdos571.Local
