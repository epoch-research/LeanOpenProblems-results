import Submission.OwnedSpokeScales

/-!
# Pool scales for higher logarithmic profiles

The same fixed numerical scales support quadratic, cubic, and quartic oriented
profiles. This file only replaces the reverse-profile term in the pool weight;
the bank-size and bad-owner estimates are unchanged.
-/

namespace OwnedSpokeScales

noncomputable section

def profileFactor (j : ℕ) : ℝ := 2 * (exponent j : ℝ) + 1

def profilePowerWeight (q j : ℕ) : ℝ := density j * profileFactor j ^ q

def poolPowerWeight (q j : ℕ) : ℝ :=
  (threshold j : ℝ) ^ 2 + farPoolWeight j + profileFactor j ^ q

theorem profileFactor_ge_one (j : ℕ) : 1 ≤ profileFactor j := by
  unfold profileFactor
  have h : 0 ≤ (exponent j : ℝ) := by positivity
  linarith

theorem profileFactor_nonneg (j : ℕ) : 0 ≤ profileFactor j :=
  (by norm_num : (0 : ℝ) ≤ 1).trans (profileFactor_ge_one j)

theorem profileFactor_succ_le (j : ℕ) : profileFactor (j + 1) ≤ 2 * profileFactor j := by
  simp only [profileFactor, exponent_succ, Nat.cast_mul, Nat.cast_ofNat]
  linarith

theorem density_le_thirtysecond (j : ℕ) : density j ≤ 1 / 32 := by
  have he : 5 ≤ 2 ^ (j + 17) := by
    have h := sampling_exponent_ge_eight j
    omega
  calc
    density j ≤ (1 / 2 : ℝ) ^ 5 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) he
    _ = 1 / 32 := by norm_num

theorem profilePowerWeight_nonneg (q j : ℕ) : 0 ≤ profilePowerWeight q j :=
  mul_nonneg (density_nonneg j) (pow_nonneg (profileFactor_nonneg j) q)

theorem poolPowerWeight_nonneg (q j : ℕ) : 0 ≤ poolPowerWeight q j :=
  add_nonneg (add_nonneg (sq_nonneg _) (farPoolWeight_nonneg j))
    (pow_nonneg (profileFactor_nonneg j) q)

/-- The geometric ratio is uniform for every logarithmic exponent at most four. -/
theorem profilePowerWeight_halves {q : ℕ} (hq : q ≤ 4) (j : ℕ) :
    profilePowerWeight q (j + 1) ≤ profilePowerWeight q j / 2 := by
  have hq' : (2 : ℝ) ^ q ≤ 16 := by
    calc
      (2 : ℝ) ^ q ≤ (2 : ℝ) ^ 4 := pow_le_pow_right₀ (by norm_num) hq
      _ = 16 := by norm_num
  have hp := density_le_thirtysecond j
  calc
    profilePowerWeight q (j + 1) = density j ^ 2 * profileFactor (j + 1) ^ q := by
      rw [profilePowerWeight, density_succ]
    _ ≤ density j ^ 2 * (2 * profileFactor j) ^ q :=
      mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (profileFactor_nonneg (j + 1)) (profileFactor_succ_le j) q)
        (sq_nonneg _)
    _ = ((2 : ℝ) ^ q * density j) * profilePowerWeight q j := by
      unfold profilePowerWeight
      rw [mul_pow]
      ring
    _ ≤ (16 * density j) * profilePowerWeight q j :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hq' (density_nonneg j)) (profilePowerWeight_nonneg q j)
    _ ≤ (1 / 2) * profilePowerWeight q j :=
      mul_le_mul_of_nonneg_right (by linarith) (profilePowerWeight_nonneg q j)
    _ = profilePowerWeight q j / 2 := by ring

theorem profilePowerWeight_zero_le_half {q : ℕ} (hq : q ≤ 4) :
    profilePowerWeight q 0 ≤ 1 / 2 := by
  have hpow : profileFactor 0 ^ q ≤ profileFactor 0 ^ 4 :=
    pow_le_pow_right₀ (profileFactor_ge_one 0) hq
  have hf : profileFactor 0 ^ 4 ≤ (2 : ℝ) ^ 88 := by
    norm_num [profileFactor, exponent]
  calc
    profilePowerWeight q 0 ≤ density 0 * (2 : ℝ) ^ 88 :=
      mul_le_mul_of_nonneg_left (hpow.trans hf) (density_nonneg 0)
    _ ≤ 1 / 2 := half_pow_mul_two_pow_le_half (by norm_num)

theorem sum_profilePowerWeight_le_one {q : ℕ} (hq : q ≤ 4) (I : Finset ℕ) :
    ∑ j ∈ I, profilePowerWeight q j ≤ 1 := by
  have h := sum_finset_le_two_mul_of_halving (profilePowerWeight q)
    (profilePowerWeight_nonneg q) (profilePowerWeight_halves hq) I
  have h0 := profilePowerWeight_zero_le_half hq
  linarith

/-- The joint expected cost coefficient stays at most three for exponents `0` through `4`. -/
theorem sum_density_mul_poolPowerWeight_le_three {q : ℕ} (hq : q ≤ 4) (I : Finset ℕ) :
    ∑ j ∈ I, density j * poolPowerWeight q j ≤ 3 := by
  have hc := sum_comparableWeight_le_one I
  have hf := sum_density_mul_farPoolWeight_le_one I
  have hp := sum_profilePowerWeight_le_one hq I
  have he : ∑ j ∈ I, density j * poolPowerWeight q j =
      (∑ j ∈ I, comparableWeight j) + (∑ j ∈ I, density j * farPoolWeight j) +
      ∑ j ∈ I, profilePowerWeight q j := by
    simp only [poolPowerWeight, mul_add, Finset.sum_add_distrib,
      comparableWeight, profilePowerWeight]
  rw [he]
  linarith

@[simp] theorem poolPowerWeight_two (j : ℕ) : poolPowerWeight 2 j = poolWeight j := rfl

end

end OwnedSpokeScales
