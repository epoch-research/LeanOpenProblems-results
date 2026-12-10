import Submission.ReserveSample
import Submission.ClassesScale

/-! # Polynomial budget for the simultaneous sample -/

-- Permit numerals up to the stated large-order exponent during elaboration.
set_option exponentiation.threshold 10000

namespace EG184.Reserve

/-- Up to `3*m^3` tests fit in the exponential budget. We use only the
single term of degree eight of the exponential series. -/
private theorem exp_budget {p m k : ℕ} (hp : 2 ≤ p) (hm : p^10000 ≤ m) (hk : k ≤ 3*m^3) :
    2 * (k : ℝ) ≤ Real.exp (((m / p^64 : ℕ) : ℝ) / p / 4) := by
  let d := m / p^64
  have hp0 : 0 < p := by omega
  have hpow (i : ℕ) (hi : i ≤ 10000) : p^i ≤ m := (Nat.pow_le_pow_right hp0 hi).trans hm
  have h32 : 32 ≤ p^5 := Nat.pow_le_pow_left hp 5
  have hd : 32*p^66 ≤ d := by
    apply (Nat.le_div_iff_mul_le (pow_pos hp0 64)).mpr
    calc
      (32*p^66)*p^64 ≤ (p^5*p^66)*p^64 := by gcongr
      _ = p^135 := by ring
      _ ≤ m := hpow _ (by decide)
  have hmd : m * (4*p)^2 ≤ d^2 := calc
    _ ≤ (2*p^64*d) * (4*p)^2 := Nat.mul_le_mul_right _ (Classes.floor_cover (pow_pos hp0 64) (hpow _ (by decide)))
    _ = (32*p^66)*d := by ring
    _ ≤ d^2 := by simpa [pow_two] using Nat.mul_le_mul_right d hd
  have hP : (0 : ℝ) < p := by exact_mod_cast hp0
  have hM : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hlarge : 241920 ≤ m := calc
    241920 ≤ 2^18 := by decide
    _ ≤ p^18 := Nat.pow_le_pow_left hp 18
    _ ≤ m := hpow _ (by decide)
  have hs : (m : ℝ) ≤ ((d : ℝ)/p/4)^2 := by
    rw [div_div, mul_comm (p : ℝ) 4, div_pow]
    apply (le_div_iff₀ (by positivity)).mpr
    exact_mod_cast hmd
  calc
    2 * (k : ℝ) ≤ 6 * (m : ℝ)^3 := by
      have : (k : ℝ) ≤ 3*(m : ℝ)^3 := by exact_mod_cast hk
      linarith
    _ ≤ (m : ℝ)^4 / 40320 := by
      have h : (241920 : ℝ) ≤ m := by exact_mod_cast hlarge
      nlinarith only [mul_le_mul_of_nonneg_right h (pow_nonneg hM 3)]
    _ ≤ (((d : ℝ)/p/4)^2)^4 / 40320 := by gcongr
    _ = ((d : ℝ)/p/4)^8 / (Nat.factorial 8 : ℝ) := by norm_num [← pow_mul, Nat.factorial]
    _ ≤ _ := Real.pow_div_factorial_le_exp _ (by positivity) _

/-- The simultaneous sampling guarantee in integral form, with the parameters
used for the reserve. No growth assumption involving `log m` is necessary. -/
theorem sample {α : Type*} [DecidableEq α] {W : Finset α} {𝒜 : Finset (Finset α)} {p m : ℕ}
    (hp : 2 ≤ p) (hm : p^10000 ≤ m) (hs : m/(2*p) ≤ W.card)
    (hsub : ∀ A ∈ 𝒜, A ⊆ W) (hcount : 𝒜.card ≤ 3*m^3) :
    ∃ R ⊆ W, p * R.card ≤ 2 * W.card ∧
      ∀ A ∈ 𝒜, A.card ≤ p * (R ∩ A).card + m/p^64 := by
  apply sample_of_exp_budget hp _ hsub (exp_budget hp hm hcount)
  apply le_trans _ hs
  apply (Nat.le_div_iff_mul_le (by positivity)).mpr
  calc
    (12*p)*(2*p) = 24*p^2 := by ring
    _ ≤ p^5*p^2 := Nat.mul_le_mul_right _ ((show 24 ≤ 2^5 by decide).trans (Nat.pow_le_pow_left hp 5))
    _ = p^7 := (pow_add p 5 2).symm
    _ ≤ p^10000 := Nat.pow_le_pow_right (by omega) (by decide)
    _ ≤ m := hm

end EG184.Reserve
