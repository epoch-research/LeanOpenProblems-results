import FormalConjecturesUtil

/-! # Interpolating extremal-number lower bounds from geometric samples -/

namespace E571

open Asymptotics Filter SimpleGraph

/-- A lower bound for extremal edge density on `N` vertices still holds on `n ≤ N` vertices. -/
private theorem choose_le_mul_extremalNumber_of_le {V : Type*} (H : SimpleGraph V)
    {n N k : ℕ} (hn : 2 ≤ n) (hnN : n ≤ N) (hN : N.choose 2 ≤ k * extremalNumber N H) :
    (n.choose 2 : ℝ) ≤ (k : ℝ) * extremalNumber n H := by
  have hmono := antitoneOn_extremalNumber_div_choose_two H hn (hn.trans hnN) hnN
  have hnpos : 0 < (n.choose 2 : ℝ) := by exact_mod_cast Nat.choose_pos hn
  have hNpos : 0 < (N.choose 2 : ℝ) := by exact_mod_cast Nat.choose_pos (hn.trans hnN)
  have h₁ : (1 : ℝ) ≤ k * (extremalNumber N H / N.choose 2 : ℝ) := by
    rw [← mul_div_assoc, le_div_iff₀ hNpos, one_mul]
    exact_mod_cast hN
  have h₂ := h₁.trans (mul_le_mul_of_nonneg_left hmono (Nat.cast_nonneg k))
  simpa only [← mul_div_assoc, le_div_iff₀ hnpos, one_mul] using h₂

/-- A lower bound at the sample sizes `(2^(m+1))^b` gives a power lower bound at all
sufficiently large sizes. There is no finiteness or nonemptiness assumption on `H`. -/
theorem isBigO_rpow_extremalNumber_of_geometric {V : Type*} (H : SimpleGraph V)
    {a b : ℕ} (hb : 0 < b)
    (hs : ∀ᶠ m : ℕ in atTop, ((2 ^ (m + 1)) ^ b).choose 2 ≤
      (2 ^ (m + 1)) ^ a * extremalNumber ((2 ^ (m + 1)) ^ b) H) :
    IsBigO atTop (fun n : ℕ => (n : ℝ) ^ (2 - (a : ℝ) / b))
      (fun n : ℕ => (extremalNumber n H : ℝ)) := by
  obtain ⟨M, hM⟩ := eventually_atTop.mp hs
  have hbase : 1 < (2 : ℕ) ^ b := one_lt_pow₀ (by decide) hb.ne'
  refine isBigO_iff.mpr ⟨4 * (2 : ℝ) ^ a, ?_⟩
  filter_upwards [eventually_ge_atTop (2 : ℕ), eventually_ge_atTop (((2 : ℕ) ^ b) ^ M)]
    with n hn hnM
  -- Bracket `n` between consecutive powers of `2 ^ b`.
  let m := Nat.log (2 ^ b) n
  have hm : M ≤ m := Nat.le_log_of_pow_le hbase hnM
  have hlow : ((2 : ℕ) ^ m) ^ b ≤ n := by
    rw [pow_right_comm]
    exact Nat.pow_log_le_self _ (by omega)
  have hhigh : n ≤ ((2 : ℕ) ^ (m + 1)) ^ b := by
    rw [pow_right_comm]
    exact (Nat.lt_pow_succ_log_self hbase n).le
  -- The upper sample bounds density, and the lower one bounds the power in its denominator.
  have hd : (n.choose 2 : ℝ) ≤ (2 : ℝ) ^ a * ((2 : ℝ) ^ m) ^ a * extremalNumber n H := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_mul, pow_succ', mul_pow] using
      choose_le_mul_extremalNumber_of_le H hn hhigh (hM m hm)
  have hp : ((2 : ℝ) ^ m) ^ a ≤ (n : ℝ) ^ ((a : ℝ) / b) := calc
    _ = (((2 : ℝ) ^ m) ^ b) ^ ((a : ℝ) / b) := by
      rw [← Real.rpow_natCast_mul (by positivity), mul_div_cancel₀ _ (by exact_mod_cast hb.ne'),
        Real.rpow_natCast]
    _ ≤ _ := Real.rpow_le_rpow (by positivity) (by exact_mod_cast hlow) (by positivity)
  have hn₂ : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hchoose : (n : ℝ) ^ 2 ≤ 4 * (n.choose 2 : ℝ) := by
    rw [Nat.cast_choose_two]
    nlinarith [mul_nonneg (Nat.cast_nonneg n) (sub_nonneg.mpr hn₂)]
  have hnpos : 0 < (n : ℝ) := by linarith
  simp only [Real.norm_natCast, Real.norm_of_nonneg (Real.rpow_nonneg hnpos.le _)]
  rw [Real.rpow_sub hnpos, Real.rpow_two, div_le_iff₀ (Real.rpow_pos_of_pos hnpos _)]
  calc
    (n : ℝ) ^ 2 ≤ 4 * (n.choose 2 : ℝ) := hchoose
    _ ≤ 4 * ((2 : ℝ) ^ a * ((2 : ℝ) ^ m) ^ a * extremalNumber n H) := by gcongr
    _ ≤ 4 * ((2 : ℝ) ^ a * (n : ℝ) ^ ((a : ℝ) / b) * extremalNumber n H) := by gcongr
    _ = _ := by ring

end E571
