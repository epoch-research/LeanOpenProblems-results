import Submission.VW.ScaleDefs

/-! Guard and size estimates on the test lengths. -/

namespace VW

open Filter

private theorem eventually_monomial_le_geometric (K d : ℕ) {b : ℝ} (hb : 1 < b) :
    ∀ᶠ n : ℕ in atTop, (K : ℝ) * (n : ℝ) ^ d ≤ b ^ n := by
  have h := (isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) d hb).const_mul_left (K : ℝ)
  simpa [norm_mul, norm_pow, Real.norm_of_nonneg (zero_le_one.trans hb.le)] using h.eventuallyLE

private theorem quartic_le_len {m : ℕ} (hm : 0 < m) (n : ℕ) : n ^ 4 ≤ len m n :=
  Nat.le_mul_of_pos_left _ (show 0 < 8 * m ^ 2 by positivity)

/-- The exponential at the local scale absorbs both the length and any local count. -/
private theorem eventually_local_budget (m C : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ P ≤ (n + 1) ^ C,
      16 * (len m n : ℝ) * (P : ℝ) ≤ Real.exp ((n : ℝ) / 128) := by
  let K := 16 * (8 * m ^ 2) * 2 ^ C
  have hb : 1 < Real.exp (1 / 128) := Real.one_lt_exp_iff.mpr (by norm_num)
  filter_upwards [eventually_monomial_le_geometric K (4 + C) hb, eventually_ge_atTop 1] with n h hn
  intro P hP
  have hP' : P ≤ (2 * n) ^ C := hP.trans (Nat.pow_le_pow_left (by omega) _)
  calc
    16 * (len m n : ℝ) * (P : ℝ) ≤ 16 * (len m n : ℝ) * (((2 * n) ^ C : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hP') (by positivity)
    _ = (K : ℝ) * (n : ℝ) ^ (4 + C) := by
      simp only [K, len, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, pow_add, mul_pow]
      ring
    _ ≤ Real.exp (1 / 128) ^ n := h
    _ = Real.exp ((n : ℝ) / 128) := by rw [← Real.exp_nat_mul]; congr 1; ring

private theorem charge_le_quarter (k P : ℕ) (x : ℝ)
    (h : 16 * (k : ℝ) * (P : ℝ) ≤ Real.exp (x / 128)) :
    (k : ℝ) * (4 * (P : ℝ) * Real.exp (-x / 128)) ≤ 1 / 4 := by
  rw [neg_div, Real.exp_neg, ← mul_assoc, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  linarith only [h]

/-- For fixed polynomial and cubic-exponential count bounds, both guard charges
are eventually at most a quarter, uniformly in the counts. -/
theorem eventually_guardCost (m C : ℕ) (hm : 0 < m) :
    ∀ᶠ n : ℕ in atTop, ∀ P ≤ (n + 1) ^ C, ∀ T ≤ 2 ^ (C * n ^ 3),
      guardCost (len m n) n P T ≤ 1 / 2 := by
  filter_upwards [eventually_local_budget m C, eventually_ge_atTop (128 * C + 1)] with n hlocal hn
  intro P hP T hT
  have hsep : 128 * (C * n ^ 3) + n ≤ len m n := calc
    _ ≤ 128 * (C * n ^ 3) + n ^ 3 := Nat.add_le_add_left (Nat.le_self_pow (by decide) n) _
    _ = (128 * C + 1) * n ^ 3 := by ring
    _ ≤ n * n ^ 3 := Nat.mul_le_mul_right _ hn
    _ = n ^ 4 := by ring
    _ ≤ len m n := quartic_le_len hm n
  have hk : 16 * (len m n : ℝ) ≤ Real.exp ((n : ℝ) / 128) := by
    simpa using hlocal 1 (Nat.one_le_pow _ _ n.succ_pos)
  have hTexp : (T : ℝ) ≤ Real.exp (C * n ^ 3 : ℕ) := calc
    _ ≤ (2 : ℝ) ^ (C * n ^ 3) := by exact_mod_cast hT
    _ ≤ Real.exp 1 ^ (C * n ^ 3) := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le _
    _ = _ := by rw [← Real.exp_nat_mul, mul_one]
  have htotal : 16 * (len m n : ℝ) * (T : ℝ) ≤ Real.exp ((len m n : ℝ) / 128) := calc
    _ ≤ Real.exp ((n : ℝ) / 128) * Real.exp (C * n ^ 3 : ℕ) :=
      mul_le_mul hk hTexp (Nat.cast_nonneg _) (Real.exp_pos _).le
    _ ≤ _ := by
      rw [← Real.exp_add, Real.exp_le_exp]
      have hs : 128 * ((C * n ^ 3 : ℕ) : ℝ) + n ≤ (len m n : ℝ) := by exact_mod_cast hsep
      linarith only [hs]
  rw [guardCost, mul_add]
  exact (add_le_add (charge_le_quarter _ _ _ (hlocal P hP))
    (charge_le_quarter _ _ _ htotal)).trans (by norm_num)

/-- The numerical size conditions hold throughout the interval for `p`. In fact,
only its lower endpoint matters; no primality or divisibility is used. -/
theorem eventually_scale_bounds (A m : ℕ) (hA : 2 ≤ A) (hm : 0 < m) :
    ∀ᶠ n : ℕ in atTop, ∀ p : ℕ, low A n < p → p ≤ 2 * low A n →
      2 ≤ len m n ∧ 2 * m < len m n ∧ 0 < n ∧ n ≤ len m n ∧
      32 * (m ^ 2 + 1) ≤ n ∧ len m n < p ∧ 0 < mult n ∧
      mult n < p ∧ ((len m n) ^ 3) ^ (m ^ 2) ≤ p := by
  let d := 3 * m ^ 2
  have hpoly := eventually_monomial_le_geometric ((8 * m ^ 2) ^ d) (4 * d) (b := 2) (by norm_num)
  filter_upwards [hpoly, eventually_ge_atTop (32 * (m ^ 2 + 1))] with n hc hr
  intro p hp _
  have hn : 0 < n := by omega
  have hnk : n ≤ len m n := (Nat.le_self_pow (by decide : 4 ≠ 0) n).trans (quartic_le_len hm n)
  have hbig : 2 ^ (n ^ 3) < p := calc
    2 ^ (n ^ 3) ≤ 2 ^ (128 * n ^ 4) := Nat.pow_le_pow_right (by decide) <|
      (Nat.pow_le_pow_right hn (by decide : 3 ≤ 4)).trans (Nat.le_mul_of_pos_left _ (by decide))
    _ ≤ low A n := Nat.pow_le_pow_left hA _
    _ < p := hp
  have hcode : (len m n) ^ d < p := calc
    (len m n) ^ d = (8 * m ^ 2) ^ d * n ^ (4 * d) := by rw [len, mul_pow, pow_mul n 4 d]
    _ ≤ 2 ^ n := by exact_mod_cast hc
    _ ≤ 2 ^ (n ^ 3) := Nat.pow_le_pow_right (by decide) (Nat.le_self_pow (by decide) n)
    _ < p := hbig
  have hkp : len m n < p := (Nat.le_self_pow (show 3 * m ^ 2 ≠ 0 by positivity) _).trans_lt hcode
  have hLp : mult n < p := calc
    n.factorial ^ n ≤ ((2 ^ n) ^ n) ^ n := Nat.pow_le_pow_left
      (n.factorial_le_pow.trans (Nat.pow_le_pow_left n.lt_two_pow_self.le _)) _
    _ = 2 ^ (n ^ 3) := by rw [← pow_mul, ← pow_mul]; congr 1; ring
    _ < p := hbig
  have hm' : m ≤ m ^ 2 := Nat.le_self_pow (by decide) m
  exact ⟨by omega, by omega, hn, hnk, hr, hkp, pow_pos n.factorial_pos _, hLp,
    by simpa only [d, pow_mul] using hcode.le⟩

end VW
