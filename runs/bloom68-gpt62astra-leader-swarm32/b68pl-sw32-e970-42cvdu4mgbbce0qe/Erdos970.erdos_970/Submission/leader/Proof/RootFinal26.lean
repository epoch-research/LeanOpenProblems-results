import Submission.Proof.Base25
import Submission.Proof.RootSum26

/-! The quadratic Jacobsthal bound from a uniform upper profile for the local square-root sieve. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos970.RootScale26

open Real Filter

theorem endpoint_of_local {b : ℝ} (hb : 4 < b * (Real.log 2 + 1/2))
    (good : Erdos970.RootScale26.localBound b) :
    ∃ C > (0 : ℝ), ∀ k : ℕ, 0 < k → (Erdos970.packedJacobsthalFunction k : ℝ) ≤ C * k^2 := by
  obtain ⟨hb0, β, hβ, hβm⟩ := Erdos970.RootScale26.reserve hb
  apply Root25.of_small_excess β hβm
  intro ε he
  filter_upwards [Erdos970.RootScale26.small_excess hb0 hβ good ε he] with H h P _ hP a _
  exact h P hP a

#print axioms endpoint_of_local
end Erdos970.RootScale26
