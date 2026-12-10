import Submission.TreeCode

/-! # Injectivity of the raw tree code modulo its power-of-two modulus -/

namespace Erdos1Code

private theorem eq_of_two_dvd_bit_sub :
    ∀ a b : Bool, (2 : ℤ) ∣ bit b - bit a → a = b := by decide

theorem raw_inj (h : ℕ) (x y : Word h) (hd : B h ∣ raw h y - raw h x) : x = y := by
  induction h with
  | zero => exact eq_of_two_dvd_bit_sub x y hd
  | succ h ih =>
    obtain ⟨a, xl, xr⟩ := x
    obtain ⟨b, yl, yr⟩ := y
    obtain ⟨k, hk⟩ := hd
    simp only [raw, B] at hk
    -- The other terms and the modulus are even, while the root coefficient is odd.
    have hab : a = b := by
      apply eq_of_two_dvd_bit_sub
      apply (Int.isCoprime_two_left.mpr (Q_odd (h + 1))).dvd_of_dvd_mul_left
      refine ⟨B h * B h * k - (B h - Q h) * (raw h yl - raw h xl) -
        B h * (raw h yr - raw h xr), ?_⟩
      linear_combination hk
    subst b
    -- After canceling 2, the left coefficient is −Q modulo B, a unit modulo B.
    have hcop : IsCoprime (B h) (Q h) := by
      rw [B_pow]
      exact (Int.isCoprime_two_left.mpr (Q_odd h)).pow_left
    have hl : xl = yl := by
      apply ih xl yl
      apply hcop.dvd_of_dvd_mul_left
      refine ⟨(raw h yl - raw h xl) + (raw h yr - raw h xr) - B h * k, ?_⟩
      apply mul_left_cancel₀ (two_ne_zero : (2 : ℤ) ≠ 0)
      linear_combination -hk
    subst yl
    -- Only the right difference remains, with coefficient 2 * B h.
    have hr : xr = yr := by
      apply ih xr yr
      refine ⟨k, ?_⟩
      apply mul_left_cancel₀ (mul_ne_zero two_ne_zero (B_pos h).ne')
      linear_combination hk
    subst yr
    rfl

end Erdos1Code
