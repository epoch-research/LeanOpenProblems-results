import Submission.PNDef
import Submission.PNRampBounds

/-! # Power savings in the smoothed Perron formula -/

set_option autoImplicit false
noncomputable section
namespace E970.PN
open Filter Real

namespace RampContour

/-- The left edge gains an exponential. The horizontal edges and the tails
save two powers and one power of the height respectively. Bound each term
by a constant times `x / T^(A+1)` and absorb the constants in the last `T`. -/
private lemma error_bound {A k : ℕ} (hk : A + 2000 ≤ k) :
    ∀ᶠ T : ℝ in atTop, ∀ x : ℝ, 0 < x →
      2 * (x * exp (-(T^100)) * T^200) * (2 * T^k) +
        2 * (3 * x * T^200 / (T^k)^2) + 2 * (3 * x * (2*T^200)^4 / T^k) ≤ x/T^A := by
  filter_upwards [eventually_ge_atTop 106,
    (tendsto_exp_div_pow_atTop (200 + k + (A + 1))).eventually_ge_atTop 1]
    with T hT he x hx
  have h₁ : 1 ≤ T := by linarith
  have h₀ : 0 < T := zero_lt_one.trans_le h₁
  have hl : exp (-(T^100)) * T^200 * T^k ≤ 1 / T^(A+1) := by
    rw [exp_neg, inv_mul_eq_div, div_mul_eq_mul_div,
      div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add, ← pow_add]
    have h := (le_div_iff₀ (by positivity)).mp he
    rw [one_mul] at h
    exact h.trans (exp_le_exp.mpr (le_self_pow₀ h₁ (by norm_num)))
  have hh : T^200 / (T^k)^2 ≤ 1 / T^(A+1) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add, ← pow_mul]
    exact pow_le_pow_right₀ h₁ (by omega)
  have ht : (T^200)^4 / T^k ≤ 1 / T^(A+1) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_mul, ← pow_add]
    exact pow_le_pow_right₀ h₁ (by omega)
  calc
    _ = 4 * x * (exp (-(T^100)) * T^200 * T^k) +
          6 * x * (T^200 / (T^k)^2) + 96 * x * ((T^200)^4 / T^k) := by ring
    _ ≤ 4 * x * (1 / T^(A+1)) + 6 * x * (1 / T^(A+1)) +
          96 * x * (1 / T^(A+1)) := by gcongr
    _ = 106 * x / T^(A+1) := by ring
    _ ≤ _ := by
      rw [div_le_div_iff₀ (by positivity) (by positivity), pow_succ]
      calc
        _ ≤ T * x * T^A := by gcongr
        _ = _ := by ring

end RampContour

/-- The smoothed estimate for positive `x`. The hypothesis `0 < x` is essential
here because `Real.log` is unchanged by negation. -/
theorem ramp_bound (hm : MellinFormula) (hb : AbsBound) :
    ∀ A : ℕ, ∃ k : ℕ, ∀ᶠ T : ℝ in atTop,
      ∀ x : ℝ, 0 < x → T^200 ≤ log x → log x ≤ 2*T^200 →
        ∀ a : ℕ → ℂ, Small a → Nice a T k → ‖ramp x a‖ ≤ x/T^A := by
  intro A
  let k := A + 2000
  refine ⟨k, ?_⟩
  obtain ⟨u, hu⟩ := eventually_atTop.mp hb
  filter_upwards [eventually_ge_atTop 2,
    (tendsto_pow_atTop (by norm_num : 200 ≠ 0)).eventually_ge_atTop u,
    RampContour.error_bound (A := A) (k := k) le_rfl] with T hT hTu he x hx hx₁ hx₂ a ha hn
  have hline := (hu (log x) (hTu.trans hx₁) a ha).1
  exact (RampContour.ramp_estimate hm hT hx hx₁ hx₂ ha hn hline).trans (he x hx)

end E970.PN
