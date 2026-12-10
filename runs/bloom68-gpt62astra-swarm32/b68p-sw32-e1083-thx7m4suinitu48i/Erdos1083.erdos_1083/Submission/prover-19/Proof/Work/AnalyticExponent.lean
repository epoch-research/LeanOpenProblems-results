import FormalConjecturesUtil
/-! # Power exponents with a vanishing error -/
open Filter
namespace Erdos1083

theorem exponent_iff {a : ℝ} {f : ℕ → ℝ} :
    (∃ o : ℕ → ℝ, o =o[atTop] (1 : ℕ → ℝ) ∧
      ∀ᶠ n : ℕ in atTop, f n = (n : ℝ) ^ (a - o n)) ↔
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      (n : ℝ) ^ (a - ε) ≤ f n ∧ f n ≤ (n : ℝ) ^ (a + ε)) := by
  constructor
  · rintro ⟨o, ho, he⟩ ε hε
    filter_upwards [ho.bound hε, he, eventually_ge_atTop 2] with n hn he hn₂
    have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hlohi : -ε ≤ o n ∧ o n ≤ ε := by
      apply abs_le.mp
      simpa using hn
    rw [he]
    constructor <;> apply Real.rpow_le_rpow_of_exponent_le hn' <;> linarith [hlohi.1, hlohi.2]
  · intro h
    refine ⟨fun n ↦ a - Real.log (f n) / Real.log (n : ℝ), ?_, ?_⟩
    · rw [Asymptotics.isLittleO_iff]
      intro ε hε
      filter_upwards [h ε hε, eventually_ge_atTop 2] with n hn hn₂
      have hx : 1 < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
      have hp : 0 < (n : ℝ) := by positivity
      have hf : 0 < f n := (Real.rpow_pos_of_pos hp _).trans_le hn.1
      have hlog : 0 < Real.log (n : ℝ) := Real.log_pos hx
      have hlo := (Real.rpow_le_iff_le_log hp hf).1 hn.1
      have hhi := (Real.le_rpow_iff_log_le hf hp).1 hn.2
      have b₁ := (le_div_iff₀ hlog).2 hlo
      have b₂ := (div_le_iff₀ hlog).2 hhi
      simp only [Real.norm_eq_abs, Pi.one_apply, abs_one, mul_one]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · filter_upwards [h 1 zero_lt_one, eventually_ge_atTop 2] with n hn hn₂
      have hx : 1 < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
      have hp : 0 < (n : ℝ) := by positivity
      have hf : 0 < f n := (Real.rpow_pos_of_pos hp _).trans_le hn.1
      simp only [sub_sub_cancel]
      rw [Real.rpow_def_of_pos hp]
      field_simp [(Real.log_pos hx).ne']
      rw [Real.exp_log hf]
end Erdos1083
