import Submission.HeavyController713
import Submission.Route713.ShadowInverse

namespace HeavyTag713.Controller
open Filter Route713

/-- Both counts sum natural-number truncated excess over ordered, distinct vertices. -/
private theorem offExcess_eq_excess {V : Type*} [Fintype V] (Q : SimpleGraph V) :
    Rounding.offExcess Q = Robust.excess Q := by
  simp only [Rounding.offExcess, Robust.excess, Rounding.cn_eq_ncard, Robust.cn_eq_ncard,
    SimpleGraph.commonNeighbors_eq]

/-- Specialize the robust gap to the controller's sequence of square orders. -/
theorem unit_available : UnitShadow := by
  obtain ⟨ε, hε, N, hgap⟩ := Robust.unitShadow_gap
  refine ⟨ε, hε, eventually_atTop.mpr ⟨N, ?_⟩⟩
  intro j hj
  have hq : N ≤ 3 * 2^j := by
    have := j.lt_two_pow_self
    omega
  exact fun Q hfree hdens hex =>
    hgap _ hq ⟨j, rfl⟩ Q hfree (by simpa only [offExcess_eq_excess] using hex) hdens

end HeavyTag713.Controller
