import Mathlib

/-! # Numerical bounds for the dictionary

The factor repeated `t` times has polynomial base, which eventually costs at most `n`
binary digits per repetition. One factor of two in this base pays for the three copies
of `K + 1` outside the repeated part.
-/

namespace PC

open Filter

private theorem dict_eventually_pow_le_two_pow (d : ℕ) :
    ∀ᶠ n : ℕ in atTop, n ^ d ≤ 2 ^ n := by
  filter_upwards [(isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) d one_lt_two).eventuallyLE]
    with n hn
  have h : (n : ℝ) ^ d ≤ (2 : ℝ) ^ n := by
    simpa only [norm_pow, Real.norm_natCast, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      using hn
  exact_mod_cast h

private theorem dict_radix_le_pow {n : ℕ} (hn : 5 ≤ n) :
    4 * (n ^ 16) ^ 2 + 1 ≤ n ^ 33 := calc
  _ ≤ 4 * (n ^ 16) ^ 2 + (n ^ 16) ^ 2 :=
    Nat.add_le_add_left (Nat.one_le_pow _ _ (Nat.pow_pos (by omega : 0 < n))) _
  _ = 5 * n ^ 32 := by ring
  _ ≤ n * n ^ 32 := Nat.mul_le_mul_right _ hn
  _ = _ := (pow_succ' n 32).symm

/-- The radix is eventually strictly smaller than the block size. -/
theorem dict_R_lt_B (A : ℕ) (hA : 1 ≤ A) :
    ∀ᶠ n : ℕ in atTop, 4 * (n ^ 16) ^ 2 + 1 < 2 ^ (A * n ^ 6) := by
  filter_upwards [eventually_ge_atTop (5 : ℕ), dict_eventually_pow_le_two_pow 33] with n hn hp
  calc
    _ ≤ n ^ 33 := dict_radix_le_pow hn
    _ ≤ 2 ^ n := hp
    _ < _ := Nat.pow_lt_pow_right (by decide) <|
      (lt_self_pow₀ (by omega : 1 < n) (by decide : 1 < 6)).trans_le (Nat.le_mul_of_pos_left _ hA)

/-- The dyadic block size raised to the number of slots is `2 ^ (A * k)`. -/
theorem dict_B_pow_t (A : ℕ) :
    ∀ᶠ n : ℕ in atTop, (2 ^ (A * n ^ 6) : ℕ) ^ (n ^ 10) = 2 ^ (A * n ^ 16) := by
  apply Eventually.of_forall
  intro n
  rw [← pow_mul]
  congr 1
  ring

/-- A bound on `K + 1` with an exponent of degree six. -/
theorem dict_K_succ_le_strong (A : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      n ^ 10 * (2 ^ (A * n ^ 6)) ^ 2 + 1 ≤ 2 ^ ((2 * A + 3) * n ^ 6) := by
  filter_upwards [dict_eventually_pow_le_two_pow 10, eventually_gt_atTop (0 : ℕ)] with n ht hn
  have hbits : n < 3 * n ^ 6 := by
    have := Nat.le_self_pow (by decide : 6 ≠ 0) n
    omega
  have hlt : n ^ 10 < 2 ^ (3 * n ^ 6) := ht.trans_lt (Nat.pow_lt_pow_right (by decide) hbits)
  calc
    _ ≤ 2 ^ (3 * n ^ 6) * (2 ^ (A * n ^ 6)) ^ 2 :=
      Nat.succ_le_of_lt (Nat.mul_lt_mul_of_pos_right hlt (by positivity))
    _ = _ := by rw [← pow_mul, ← pow_add]; congr 1; ring

/-- For fixed `A`, the degree-six bound implies `K + 1 ≤ 2 ^ (n ^ 7)`. -/
theorem dict_K_succ_le (A : ℕ) :
    ∀ᶠ n : ℕ in atTop, n ^ 10 * (2 ^ (A * n ^ 6)) ^ 2 + 1 ≤ 2 ^ (n ^ 7) := by
  filter_upwards [dict_K_succ_le_strong A, eventually_ge_atTop (2 * A + 3)] with n h hn
  refine h.trans (Nat.pow_le_pow_right (by decide) ?_)
  exact (Nat.mul_le_mul_right (n ^ 6) hn).trans_eq (pow_succ' n 6).symm

-- One bit is reserved in each slot to absorb factors that occur outside the `t`th power.
private theorem dict_slot_le :
    ∀ᶠ n : ℕ in atTop,
      2 * ((4 * (n ^ 16) ^ 2 + 1) ^ 2 * (2 * n ^ 16 + 1) ^ 3) ≤ 2 ^ n := by
  filter_upwards [eventually_ge_atTop (5 : ℕ), dict_eventually_pow_le_two_pow 166] with n hn hp
  have hR := dict_radix_le_pow hn
  have hD : 2 * n ^ 16 + 1 ≤ n ^ 33 := by
    apply le_trans _ hR
    have := Nat.le_self_pow (by decide : 2 ≠ 0) (n ^ 16)
    omega
  calc
    _ ≤ n * ((n ^ 33) ^ 2 * (n ^ 33) ^ 3) := Nat.mul_le_mul (by omega)
      (Nat.mul_le_mul (Nat.pow_le_pow_left hR 2) (Nat.pow_le_pow_left hD 3))
    _ = n ^ 166 := by ring
    _ ≤ 2 ^ n := hp

/-- The dictionary count fits the `2 ^ (n ^ 11)` budget for all sufficiently large `n`.
The threshold may depend on `A`. -/
theorem dict_num_le (A : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      let k := n ^ 16
      let t := n ^ 10
      let B := 2 ^ (A * n ^ 6)
      let R := 4 * k ^ 2 + 1
      let K := t * B ^ 2
      (K + 1) * (t * R ^ t * B + 1) ^ 2 * ((2 * k + 1) ^ 3) ^ t ≤ 2 ^ (n ^ 11) := by
  filter_upwards [dict_K_succ_le A, dict_slot_le, eventually_ge_atTop (3 : ℕ)] with n hK hslot hn
  intro k t B R K
  have hbits : n ^ 7 * 3 ≤ t := calc
    _ ≤ n ^ 7 * n ^ 3 := Nat.mul_le_mul_left _ (hn.trans (Nat.le_self_pow (by decide) n))
    _ = t := (pow_add n 7 3).symm
  have hlead : (K + 1) ^ 3 ≤ 2 ^ t := calc
    _ ≤ (2 ^ (n ^ 7)) ^ 3 := Nat.pow_le_pow_left hK 3
    _ = 2 ^ (n ^ 7 * 3) := (pow_mul ..).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) hbits
  have hmiddle : t * R ^ t * B + 1 ≤ (K + 1) * R ^ t := calc
    _ = (t * B) * R ^ t + 1 := by ring
    _ ≤ K * R ^ t + R ^ t := Nat.add_le_add
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left t (Nat.le_self_pow (by decide) B)))
      (Nat.one_le_pow t R (by dsimp [R]; omega))
    _ = _ := by ring
  calc
    _ ≤ (K + 1) * ((K + 1) * R ^ t) ^ 2 * ((2 * k + 1) ^ 3) ^ t := by gcongr
    _ = (K + 1) ^ 3 * (R ^ 2 * (2 * k + 1) ^ 3) ^ t := by
      rw [mul_pow (R ^ 2) _ t, ← pow_right_comm R t 2]
      ring
    _ ≤ 2 ^ t * (R ^ 2 * (2 * k + 1) ^ 3) ^ t := Nat.mul_le_mul_right _ hlead
    _ = (2 * (R ^ 2 * (2 * k + 1) ^ 3)) ^ t := (mul_pow ..).symm
    _ ≤ (2 ^ n) ^ t := Nat.pow_le_pow_left hslot t
    _ = 2 ^ (n ^ 11) := by rw [← pow_mul, ← pow_succ' n 10]

end PC
