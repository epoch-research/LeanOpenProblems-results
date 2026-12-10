import Mathlib

/-! Passing from the geometric sequence of field orders to all vertex counts. -/
namespace ET.LowerBound

/-- For each `m` a construction fits on `2*(Q^m)^b` vertices. Taking the largest
 fitting power loses only a constant in the real-power bound. -/
theorem densify {a b Q : ℕ} (hb : 0 < b) (hab : a ≤ b) (hQ : 1 < Q) (E : ℕ → ℕ)
    (hE : ∀ m, 0 < m → ∀ n, 2 * (Q^m)^b ≤ n → (Q^m)^(b+(b-a)) ≤ E n) :
    Asymptotics.IsBigO Filter.atTop (fun n : ℕ => (n : ℝ) ^ (2 - (a : ℝ) / (b : ℝ)))
      (fun n : ℕ => (E n : ℝ)) := by
  let B := Q^b
  let x : ℝ := 2 - (a : ℝ) / (b : ℝ)
  have hB : 1 < B := Nat.one_lt_pow hb.ne' hQ
  have hb' : 0 < (b : ℝ) := by exact_mod_cast hb
  have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
  have hx : 0 ≤ x := by
    dsimp [x]; linarith [(div_le_one hb').mpr hab']
  have hbx : (b : ℝ) * x = ((b+(b-a) : ℕ) : ℝ) := by
    rw [Nat.cast_add, Nat.cast_sub hab]; dsimp [x]; field_simp; ring
  apply Asymptotics.IsBigO.of_bound ((2 * (B : ℝ)) ^ x)
  filter_upwards [Filter.eventually_ge_atTop (2*B)] with n hn
  let m := Nat.log B (n/2)
  have hl : B ≤ n/2 := by omega
  have hm : 0 < m := Nat.log_pos hB hl
  have hbpow : B ^ m = (Q^m)^b := by simp only [B, ← pow_mul, Nat.mul_comm b m]
  have hfit : 2 * (Q^m)^b ≤ n := by
    rw [← hbpow]; have := Nat.pow_log_le_self B (by omega : n/2 ≠ 0); dsimp [m]; omega
  have hnext : n ≤ (2*B) * (Q^m)^b := by
    have ht := (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mp (Nat.lt_pow_succ_log_self hB (n/2))
    change n < B ^ (m+1) * 2 at ht
    rw [pow_succ, hbpow] at ht
    nlinarith only [ht]
  have hreal : (n : ℝ) ≤ (2*(B : ℝ)) * ((Q^m : ℕ) : ℝ)^b := by exact_mod_cast hnext
  change ‖(n : ℝ) ^ x‖ ≤ _ * ‖(E n : ℝ)‖
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _), Real.norm_of_nonneg (by positivity : 0 ≤ (E n : ℝ))]
  calc
    (n : ℝ)^x ≤ ((2*(B : ℝ)) * ((Q^m : ℕ) : ℝ)^b)^x := Real.rpow_le_rpow (by positivity) hreal hx
    _ = (2*(B : ℝ))^x * ((Q^m : ℕ) : ℝ)^(b+(b-a)) := by
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast_mul (by positivity), hbx, Real.rpow_natCast]
    _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast hE m hm n hfit) (by positivity)

end ET.LowerBound
