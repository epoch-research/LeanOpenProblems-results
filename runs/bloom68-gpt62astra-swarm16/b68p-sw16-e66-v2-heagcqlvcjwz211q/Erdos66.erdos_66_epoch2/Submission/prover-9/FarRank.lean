import Submission.RunBudgets

/-! # Dyadic rank for the far estimate

The graph exponent uses `log (2 ^ b)`, while the rank bound uses the slab index `b`.
The factor `log 2 / 1000` converts between them without changing the scheduled cap.
-/

namespace Erdos66.FarRank

open Filter

variable {extra : ℕ → ℕ} (R : RunBudgets.Scheduled extra)

/-- Coefficient of the dyadic index in the far exponent. -/
noncomputable def delta (b : ℕ) : ℝ :=
  (Real.log 2 / 1000) * R.G.κ (RunBudgets.dyadicSite R.G b)

/-- The scheduled edge cap at the same dyadic site as `delta`. -/
noncomputable def cap (b : ℕ) : ℕ :=
  RunBudgets.cap (R.G.e (RunBudgets.dyadicSite R.G b))

theorem delta_unit : ∀ᶠ b : ℕ in atTop, 0 ≤ delta R b ∧ delta R b ≤ 1 :=
  RunBudgets.dyadic_rate_unit R.G (d := Real.log 2 / 1000) (by positivity)

/-- Exact normalization, including at `b = 0`. -/
theorem delta_norm (b : ℕ) :
    delta R b * (b : ℝ) = R.G.κ (R.G.site (2 * 2 ^ b)) * Real.log ((2 ^ b : ℕ) : ℝ) / 1000 := by
  simp only [delta, RunBudgets.dyadicSite, pow_succ', Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  ring

theorem growth :
    Tendsto (fun b : ℕ ↦ delta R b * Real.sqrt ((b : ℝ) / cap R b)) atTop atTop := by
  simpa only [delta, cap, RunBudgets.dyadicSite, mul_assoc] using
    (RunBudgets.far_growth_dyadic R).const_mul_atTop (show 0 < Real.log 2 / 1000 by positivity)

end Erdos66.FarRank
