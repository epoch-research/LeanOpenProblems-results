import Submission.VW.ScaleDefs

/-! Saturation by factorial powers on the test lengths. -/

namespace VW

/-- A prime power dividing a positive `s ≤ k ≤ 2^n` has exponent at most `n`.
If its prime divides `u`, the power is already in `mult n`; otherwise we can cancel `u`. -/
theorem saturates_mult_of_le_two_pow {k n : ℕ} (hk : k ≤ 2 ^ n) : Saturates k n (mult n) := by
  intro s u hs hsk hu hun b hd
  rw [← Int.natAbs_dvd_natAbs] at hd ⊢
  simp only [Int.natAbs_mul, Int.natAbs_natCast, mul_assoc] at hd ⊢
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ s).2
  intro q a hq hqa
  by_cases hqu : q ∣ u
  · have ha : a ≤ n := by
      apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).1
      calc
        2 ^ a ≤ q ^ a := Nat.pow_le_pow_left hq.two_le _
        _ ≤ s := Nat.le_of_dvd hs hqa
        _ ≤ 2 ^ n := hsk.trans hk
    have hqfac : q ∣ n.factorial := hqu.trans (Nat.dvd_factorial hu hun)
    have hqmult : q ^ a ∣ mult n := (pow_dvd_pow q ha).trans (pow_dvd_pow_of_dvd hqfac n)
    exact dvd_mul_of_dvd_left hqmult _
  · exact (hq.coprime_pow_of_not_dvd hqu).symm.dvd_of_dvd_mul_left (hqa.trans hd)

/-- For each fixed `m`, the polynomial test length is eventually below `2^n`. -/
theorem eventually_len_lt_two_pow (m : ℕ) : ∀ᶠ n : ℕ in Filter.atTop, len m n < 2 ^ n := by
  have h := (isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) 4 (r := 2)
    (by norm_num)).const_mul_left (8 * (m : ℝ) ^ 2)
  filter_upwards [h.eventuallyLT_norm_of_eventually_pos (.of_forall fun n => by simp)] with n hn
  simp [norm_mul, norm_pow] at hn
  unfold len
  exact_mod_cast hn

/-- The factorial multiplier eventually saturates the test lengths. -/
theorem eventually_saturates (m : ℕ) :
    ∀ᶠ n : ℕ in Filter.atTop, Saturates (len m n) n (mult n) :=
  (eventually_len_lt_two_pow m).mono fun _ hn => saturates_mult_of_le_two_pow hn.le

/-- The multiplier fits within the cubic exponential scale, including at `n = 0`. -/
theorem mult_le_two_pow_cube (n : ℕ) : mult n ≤ 2 ^ (n ^ 3) := calc
  n.factorial ^ n ≤ (n ^ n) ^ n := Nat.pow_le_pow_left n.factorial_le_pow _
  _ ≤ ((2 ^ n) ^ n) ^ n := Nat.pow_le_pow_left (Nat.pow_le_pow_left n.lt_two_pow_self.le _) _
  _ = _ := by rw [← pow_mul, ← pow_mul, pow_succ' n 2, sq]

end VW
