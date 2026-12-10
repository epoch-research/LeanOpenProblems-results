import Submission.Stage7
import Submission.RollRemoteMargin20

/-! # Stage7 scalar bounds for a rate-controlled schedule -/

namespace Erdos66.Roll.Stage7
open Filter

/-- The schedule rates supply all prefix-size and mesh estimates needed for the
Stage7 coefficients and their summable budget. For a `World9` layout, pass
`w.layout.eq_width.symm` as the eventual width equality. -/
theorem coeff_budget_of_rates {M : Model} {width round : ℕ → ℕ}
    (H : Schedule20.Rates M) (hwidth : width =ᶠ[atTop] Schedule20.width M)
    (hsat : M.meets width round scalarTest) :
    (∀ᶠ v in atTop, Coeff M (width v) v) ∧ Summable (budget M width) := by
  have hindex := Schedule20.stage_index_bound H
  have hcoeff : ∀ᶠ v in atTop, Coeff M (width v) v := by
    apply coeff_of_meets M hsat
    · filter_upwards [hindex, eventually_ge_atTop (2 : ℕ)] with v hi hv
      refine le_trans ?_ hi
      have hv' : (2 : ℝ) ≤ v := by exact_mod_cast hv
      linarith
    · filter_upwards [hwidth, Schedule20.eta_bounds H] with v hw hη
      rw [hw]
      exact (div_le_iff₀ (Schedule20.ell_pos H v)).mp hη.2
  refine ⟨hcoeff, summable_budget M width hcoeff ?_ hindex⟩
  filter_upwards [Schedule20.ell_mesh H, Schedule20.theta_small H] with v hm hθ
  have h : 1 + 4 * Schedule20.theta M v ≤ 2 := by linarith [hθ.2]
  exact hm.2.trans (mul_le_mul_of_nonneg_right h (Schedule20.ell_pos H v).le)

end Erdos66.Roll.Stage7
