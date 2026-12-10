import Submission.VW.ScaleDefs

/-! Uniform bounds on the hard and soft flip costs along the test lengths. -/

namespace VW

open Filter

/-- Once `n` is positive, the fixed factor of two in the range of `p` can be
absorbed into the base, rather than paid for at each subsequent estimate. -/
private theorem sq_le_scale {A n p : ℕ} (hn : 0 < n) (hp : p ≤ 2 * low A n) :
    (p : ℝ) ^ 2 ≤ (((2 * A) ^ 256 : ℕ) : ℝ) ^ (n ^ 4) := by
  have hp' : p ≤ (2 * A) ^ (128 * n ^ 4) := by
    rw [mul_pow]
    exact hp.trans (Nat.mul_le_mul_right _ (Nat.le_self_pow (by positivity) 2))
  have hs : p ^ 2 ≤ ((2 * A) ^ 256) ^ (n ^ 4) := calc
    _ ≤ ((2 * A) ^ (128 * n ^ 4)) ^ 2 := Nat.pow_le_pow_left hp' _
    _ = _ := by rw [← pow_mul, ← pow_mul]; congr 1; ring
  exact_mod_cast hs

/-- First fix `J` to halve the hard base, then use geometric decay in `m`
to halve the soft base as well. Neither choice involves `C`. -/
private theorem choose_flip_bases (B : ℕ) (hB : 0 < B) :
    ∃ m J : ℕ, 0 < m ∧ 2 ≤ J ∧ (B : ℝ) * (1 / (J : ℝ)) ≤ 1 / 2 ∧
      0 ≤ 1 - 1 / (J : ℝ) ∧ (B : ℝ) * (1 - 1 / (J : ℝ)) ^ (2 * m) ≤ 1 / 2 := by
  let J := 2 * B
  let q := 1 - 1 / (J : ℝ)
  have hJ : 2 ≤ J := by dsimp only [J]; omega
  have hJ' : (2 : ℝ) ≤ J := by exact_mod_cast hJ
  have hq₀ : 0 ≤ q := sub_nonneg.mpr ((div_le_one₀ (by linarith)).mpr (by linarith))
  have hq₁ : q < 1 := sub_lt_self _ (one_div_pos.mpr (by linarith : 0 < (J : ℝ)))
  obtain ⟨s, hs⟩ := exists_pow_lt_of_lt_one (show 0 < (1 / 2 : ℝ) / (B : ℝ) by positivity) hq₁
  refine ⟨s + 1, J, Nat.succ_pos _, hJ, ?_, hq₀, ?_⟩
  · dsimp only [J]
    rw [Nat.cast_mul, Nat.cast_ofNat, mul_one_div, div_le_iff₀ (by positivity)]
    linarith
  · rw [mul_comm, ← le_div_iff₀ (by positivity : 0 < (B : ℝ))]
    exact (pow_le_pow_of_le_one hq₀ hq₁.le (by omega : s ≤ 2 * (s + 1))).trans hs.le

private theorem softUnit_le_half_pow {m n p J B : ℕ} (hm : 0 < m)
    (hq : 0 ≤ 1 - 1 / (J : ℝ)) (hp : (p : ℝ) ^ 2 ≤ (B : ℝ) ^ (n ^ 4))
    (hdamp : (B : ℝ) * (1 - 1 / (J : ℝ)) ^ (2 * m) ≤ 1 / 2) :
    softUnit p (len m n) (2 * m) J ≤ (1 / 2 : ℝ) ^ (n ^ 4) := by
  let q := 1 - 1 / (J : ℝ)
  have he : len m n / (2 * (2 * m)) = 2 * m * n ^ 4 := by
    rw [show len m n = (2 * (2 * m)) * (2 * m * n ^ 4) by unfold len; ring,
      Nat.mul_div_cancel_left _ (by positivity)]
  calc
    softUnit p (len m n) (2 * m) J = (p : ℝ) ^ 2 * (q ^ (2 * m)) ^ (n ^ 4) := by
      rw [softUnit, he, pow_mul]
    _ ≤ (B : ℝ) ^ (n ^ 4) * (q ^ (2 * m)) ^ (n ^ 4) :=
      mul_le_mul_of_nonneg_right hp (pow_nonneg (pow_nonneg hq _) _)
    _ = ((B : ℝ) * q ^ (2 * m)) ^ (n ^ 4) := (mul_pow ..).symm
    _ ≤ _ := pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hq _)) hdamp _

private theorem hard_le_half_pow {m n p J B : ℕ} (hp : (p : ℝ) ^ 2 ≤ (B : ℝ) ^ (n ^ 4))
    (hratio : (B : ℝ) * (1 / (J : ℝ)) ≤ 1 / 2) :
    2 * ((p ^ (m ^ 2) : ℕ) : ℝ) ^ 2 * (1 / (J : ℝ)) ^ (len m n / 8) ≤
      2 * (1 / 2 : ℝ) ^ (m ^ 2 * n ^ 4) := by
  have hN : ((p ^ (m ^ 2) : ℕ) : ℝ) ^ 2 ≤ (B : ℝ) ^ (m ^ 2 * n ^ 4) := calc
    _ = ((p : ℝ) ^ 2) ^ (m ^ 2) := by rw [Nat.cast_pow, pow_right_comm]
    _ ≤ ((B : ℝ) ^ (n ^ 4)) ^ (m ^ 2) := pow_le_pow_left₀ (sq_nonneg _) hp _
    _ = _ := by rw [← pow_mul, Nat.mul_comm (n ^ 4)]
  rw [show len m n / 8 = m ^ 2 * n ^ 4 by simp [len, mul_assoc], mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  calc
    _ ≤ (B : ℝ) ^ (m ^ 2 * n ^ 4) * (1 / (J : ℝ)) ^ (m ^ 2 * n ^ 4) :=
      mul_le_mul_of_nonneg_right hN (by positivity)
    _ = ((B : ℝ) * (1 / (J : ℝ))) ^ (m ^ 2 * n ^ 4) := (mul_pow ..).symm
    _ ≤ _ := pow_le_pow_left₀ (by positivity) hratio _

/-- Even with a spare factor of two, the soft prefactor is eventually at most
`2^(n^4)`: its polynomial factor costs at most `2^n`, and `C*n^3 + n ≤ n^4`. -/
private theorem eventually_soft_prefactor (m d C : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ T ≤ 2 ^ (C * n ^ 3),
      2 * (2 * T * (len m n) ^ d * d ^ d * d) ≤ 2 ^ (n ^ 4) := by
  let K := 4 * (8 * m ^ 2) ^ d * d ^ d * d
  have h := (isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) (4 * d) (r := 2)
    (by norm_num)).const_mul_left (K : ℝ)
  filter_upwards [h.eventuallyLT_norm_of_eventually_pos (.of_forall fun n => by simp),
    eventually_ge_atTop (C + 1)] with n hn hC
  simp [norm_mul, norm_pow] at hn
  have hpoly : K * n ^ (4 * d) ≤ 2 ^ n := by exact_mod_cast hn.le
  intro T hT
  calc
    2 * (2 * T * (len m n) ^ d * d ^ d * d) = T * (K * n ^ (4 * d)) := by
      dsimp only [len, K]
      rw [mul_pow (8 * m ^ 2), pow_mul]
      ring
    _ ≤ 2 ^ (C * n ^ 3) * 2 ^ n := Nat.mul_le_mul hT hpoly
    _ = 2 ^ (C * n ^ 3 + n) := (pow_add ..).symm
    _ ≤ 2 ^ (n ^ 4) := by
      apply Nat.pow_le_pow_right (by decide)
      calc
        C * n ^ 3 + n ≤ C * n ^ 3 + n ^ 3 := Nat.add_le_add_left (Nat.le_self_pow (by decide) n) _
        _ = (C + 1) * n ^ 3 := by ring
        _ ≤ n * n ^ 3 := Nat.mul_le_mul_right _ hC
        _ = _ := by ring

private theorem mul_le_half {a e : ℕ} {u : ℝ} (ha : 2 * a ≤ 2 ^ e) (hu : u ≤ (1 / 2 : ℝ) ^ e) :
    (a : ℝ) * u ≤ 1 / 2 := calc
  _ ≤ (a : ℝ) * (1 / 2 : ℝ) ^ e := mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _)
  _ ≤ 1 / 2 := by
    rw [one_div_pow, mul_one_div, div_le_iff₀ (by positivity)]
    have ha' : 2 * (a : ℝ) ≤ (2 : ℝ) ^ e := by exact_mod_cast ha
    linarith

/-- The flip parameters depend only on the lower scale `A`. The threshold for
`n` may depend on `C`, but works for all admissible `p` and `T` at once. -/
theorem exists_flip_scale (A : ℕ) (hA : 2 ≤ A) :
    ∃ m J : ℕ, 0 < m ∧ 2 ≤ J ∧ ∀ C : ℕ, ∀ᶠ n : ℕ in atTop,
      ∀ p ≤ 2 * low A n, ∀ T ≤ 2 ^ (C * n ^ 3),
        softUnit p (len m n) (2 * m) J ≤ 1 ∧
          flipCost (p ^ (m ^ 2)) p (len m n) (2 * m) T J < 1 := by
  let B := (2 * A) ^ 256
  have hA₀ : 0 < A := by omega
  have hB : 0 < B := by dsimp only [B]; positivity
  obtain ⟨m, J, hm, hJ, hratio, hq, hdamp⟩ := choose_flip_bases B hB
  refine ⟨m, J, hm, hJ, fun C => ?_⟩
  filter_upwards [eventually_soft_prefactor m (2 * m + 1) C, eventually_ge_atTop 2] with n hcoeff hn
  intro p hp T hT
  have hp' : (p : ℝ) ^ 2 ≤ (B : ℝ) ^ (n ^ 4) := sq_le_scale (by omega) hp
  have hunit := softUnit_le_half_pow hm hq hp' hdamp
  refine ⟨hunit.trans (pow_le_one₀ (by norm_num) (by norm_num)), ?_⟩
  have he : 3 ≤ m ^ 2 * n ^ 4 := calc
    3 ≤ 1 * 2 ^ 4 := by decide
    _ ≤ _ := Nat.mul_le_mul (Nat.one_le_pow _ _ hm) (Nat.pow_le_pow_left hn _)
  have hsmall : 2 * (1 / 2 : ℝ) ^ (m ^ 2 * n ^ 4) < 1 / 2 := calc
    _ ≤ 2 * (1 / 2 : ℝ) ^ 3 := mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) he) (by norm_num)
    _ < _ := by norm_num
  have hhard := (hard_le_half_pow hp' hratio).trans_lt hsmall
  have hsoft := mul_le_half (hcoeff T hT) hunit
  simpa only [flipCost, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, add_halves] using
    add_lt_add_of_lt_of_le hhard hsoft

end VW
