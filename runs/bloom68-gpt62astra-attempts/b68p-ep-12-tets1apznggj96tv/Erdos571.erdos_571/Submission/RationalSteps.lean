import FormalConjecturesUtil

/-! # Generating rational exponents by reciprocal steps -/

namespace E571

/-- The steps `y ↦ 1 / (k + 2 - y)` generate all rationals in `[0, 1)` from zero. -/
theorem rational_steps (R : ℝ → Prop) (h0 : R 0)
    (step : ∀ (x : ℝ), 0 ≤ x → x < 1 → R x → ∀ k : ℕ, R (1 / ((k : ℝ) + 2 - x)))
    (x : ℚ) (hx0 : 0 ≤ x) (hx1 : x < 1) : R (x : ℝ) := by
  have fractions : ∀ b s : ℕ, s < b → R ((s : ℝ) / b) := by
    intro b
    induction b using Nat.strong_induction_on with
    | h b ih =>
      intro s hsb
      rcases Nat.eq_zero_or_pos s with rfl | hs
      · simpa using h0
      -- With u the ceiling of b/s, the predecessor has numerator t = u*s - b.
      let u := (b - 1) / s + 1
      have hu : 2 ≤ u := Nat.succ_le_succ (Nat.div_pos (by omega : s ≤ b - 1) hs)
      have hcover : b ≤ u * s := by
        have h : b - 1 < s * u := Nat.lt_mul_div_succ _ hs
        rw [Nat.mul_comm] at h
        omega
      let t := u * s - b
      have ht : t < s := by
        dsimp only [t, u]
        rw [Nat.add_mul, Nat.one_mul]
        have := Nat.div_mul_le_self (b - 1) s
        omega
      have hsR : (0 : ℝ) < s := by exact_mod_cast hs
      have ht1 : (t : ℝ) / s < 1 := (div_lt_one hsR).2 (by exact_mod_cast ht)
      have hden : ((u - 2 : ℕ) : ℝ) + 2 - (t : ℝ) / s = (b : ℝ) / s := by
        simp [t, Nat.cast_sub hu, Nat.cast_sub hcover, sub_div, hsR.ne']
      simpa only [hden, one_div_div] using
        step _ (by positivity) ht1 (ih s hsb t ht) (u - 2)
  have hn : 0 ≤ x.num := Rat.num_nonneg.mpr hx0
  have hnd : x.num < (x.den : ℤ) := by simpa using (Rat.lt_iff x 1).mp hx1
  rw [Rat.cast_def, ← Int.toNat_of_nonneg hn, Int.cast_natCast]
  exact fractions x.den x.num.toNat ((Int.toNat_lt hn).mpr hnd)

end E571
