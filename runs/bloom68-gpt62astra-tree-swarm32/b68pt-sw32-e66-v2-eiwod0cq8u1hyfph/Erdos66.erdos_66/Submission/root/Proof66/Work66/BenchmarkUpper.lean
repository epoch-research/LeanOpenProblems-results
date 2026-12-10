import Submission.Proof66.Work66.Endpoint

/-! # A uniform bound for the binomial-harmonic benchmark -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

noncomputable section
namespace E66.Nominal
open Real

/-- The standard central-binomial and harmonic inequalities suffice for the uniform upper
envelope; in particular no asymptotic constants are needed in endpoint estimates. -/
theorem upper_of_binom_harmonic (b h : ℕ → ℝ)
    (hb : ∀ n : ℕ, ((n:ℝ)+1)*(b n)^2 ≤ 1) (hh₀ : ∀ n, 0 ≤ h n)
    (hh : ∀ n : ℕ, h n ≤ (harmonic n : ℝ) + 2 - 2/((n:ℝ)+1)) :
    Upper (fun n => b n*sqrt (h n)) 3 := by
  intro n
  have hlog₂ : log 2 ≤ log ((n:ℝ)+2) := log_le_log (by norm_num) (by linarith [Nat.cast_nonneg (α:=ℝ) n])
  have hnm : log (n:ℝ) ≤ log ((n:ℝ)+2) := by
    rcases Nat.eq_zero_or_pos n with hz|hn
    · simpa [hz] using hlog₂.trans' (by linarith [Real.log_two_gt_d9])
    exact log_le_log (Nat.cast_pos.mpr hn) (by linarith)
  have hq : 0 < (n:ℝ)+1 := by positivity
  have hlog : 0 ≤ log ((n:ℝ)+2) := by linarith [Real.log_two_gt_d9]
  have hh' : h n ≤ 9*log ((n:ℝ)+2) := by
    linarith [Real.log_two_gt_d9, harmonic_le_one_add_log n, hh n, show 0 ≤ 2/((n:ℝ)+1) by positivity]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow (3:ℝ), Real.sq_sqrt (div_nonneg hlog hq.le), mul_div, le_div_iff₀ hq, mul_pow,
    Real.sq_sqrt (hh₀ n)]
  calc _ = (((n:ℝ)+1)*(b n)^2)*(h n) := by ring
       _ ≤ 1*(h n) := mul_le_mul_of_nonneg_right (hb n) (hh₀ n)
       _ ≤ _ := by norm_num; exact hh'

end E66.Nominal
