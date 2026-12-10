import Mathlib

/-! # The private prime pool

Chebyshev's lower bound supplies many primes in the pool. On the other hand, the
product of the distinct pool primes dividing a positive integer cannot exceed it.
-/

namespace PC

/-- The primes in the interval `(n ^ 16, 2 ^ (n ^ 3)]`. -/
def privatePool (n : ℕ) : Finset ℕ :=
  (2 ^ (n ^ 3) : ℕ).primesLE \ (n ^ 16).primesLE

@[simp] theorem mem_privatePool {n p : ℕ} :
    p ∈ privatePool n ↔ p.Prime ∧ n ^ 16 < p ∧ p ≤ 2 ^ (n ^ 3) := by
  simp only [privatePool, Finset.mem_sdiff, Nat.mem_primesLE]
  grind

-- Chebyshev at a power of two, with the logarithmic error bounded by `m + 1`.
private theorem dyadic_count (m : ℕ) (hm : 0 < m) :
    2 ^ m ≤ m * (2 ^ m).primeCounting + (m + 1) := by
  have h := Chebyshev.pi_ge (2 ^ m)
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  push_cast at h
  rw [Real.log_pow] at h
  have h' := (div_le_iff₀ (mul_pos (Nat.cast_pos.mpr hm) h2)).mp h
  have hlog : Real.log ((2 : ℝ) ^ m + 1) ≤ ((m : ℝ) + 1) * Real.log 2 := calc
    _ ≤ Real.log ((2 : ℝ) ^ (m + 1)) := Real.log_le_log (by positivity) (by
      rw [pow_succ]
      have : 1 ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
      linarith)
    _ = _ := by rw [Real.log_pow, Nat.cast_add_one]
  have hh : (2 : ℝ) ^ m * Real.log 2 ≤
      ((m : ℝ) * ((2 ^ m).primeCounting : ℝ) + (m + 1)) * Real.log 2 := by linarith [h']
  exact_mod_cast (le_of_mul_le_mul_right hh h2)

private theorem count_le_pool_card (n : ℕ) :
    (2 ^ (n ^ 3)).primeCounting ≤ (privatePool n).card + (n ^ 16 + 1) := by
  rw [← Nat.primesLE_card_eq_primeCounting]
  refine (Finset.card_le_card_sdiff_add_card (t := (n ^ 16).primesLE)).trans
    (Nat.add_le_add_left ?_ _)
  rw [Nat.primesLE_eq_filter_range]
  exact (Finset.card_filter_le ..).trans_eq (Finset.card_range _)

/-- Eventually the pool contains at least `2 ^ (n ^ 3 / 2)` distinct primes. -/
theorem privatePool_large :
    ∀ᶠ n : ℕ in Filter.atTop, 2 ^ (n ^ 3 / 2) ≤ (privatePool n).card := by
  filter_upwards [Filter.eventually_ge_atTop (32 : ℕ)] with n hn
  let m := n ^ 3
  let B := 2 ^ (m / 2)
  have hm : 0 < m := Nat.pow_pos (by omega : 0 < n)
  have hexp : n * 16 ≤ m / 2 := by
    apply (Nat.le_div_iff_mul_le (by decide)).2
    calc
      n * 16 * 2 = 32 * n := by ring
      _ ≤ n ^ 2 * n := Nat.mul_le_mul_right n (hn.trans (Nat.le_self_pow (by decide) n))
      _ = m := (pow_succ n 2).symm
  have hcut : n ^ 16 < B := calc
    n ^ 16 < (2 ^ n) ^ 16 := Nat.pow_lt_pow_left Nat.lt_two_pow_self (by decide)
    _ = 2 ^ (n * 16) := (pow_mul ..).symm
    _ ≤ B := Nat.pow_le_pow_right (by decide) hexp
  have hlin : 4 * m ≤ n ^ 16 := calc
    4 * m ≤ n * m := Nat.mul_le_mul_right m (by omega)
    _ = n ^ 4 := (pow_succ' n 3).symm
    _ ≤ n ^ 16 := Nat.pow_le_pow_right (by omega) (by decide)
  have hsq : B ^ 2 ≤ 2 ^ m := by
    dsimp only [B]
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self m 2)
  -- A smaller pool would give `π(2^m) ≤ 2B`. Chebyshev would then force `2^m < B²`.
  by_contra! hsmall
  change (privatePool n).card < B at hsmall
  have hpi : (2 ^ m).primeCounting ≤ 2 * B := by
    have h := count_le_pool_card n
    change (2 ^ m).primeCounting ≤ _ at h
    omega
  refine (not_lt_of_ge hsq) ?_
  calc
    2 ^ m ≤ m * (2 ^ m).primeCounting + (m + 1) := dyadic_count m hm
    _ ≤ m * (2 * B) + B := Nat.add_le_add (Nat.mul_le_mul_left m hpi) (by omega)
    _ = (2 * m + 1) * B := by ring
    _ < B * B := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
    _ = B ^ 2 := (pow_two B).symm

/-- Uniformly over positive `M` in the indicated range, at most `n ^ 7` pool primes
can divide `M`. The threshold for `n` may depend on `A`, but not on `M`. -/
theorem privatePool_dvd_card_le (A : ℕ) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ M : ℕ, 0 < M → M ≤ n ^ 10 * (2 ^ (A * n ^ 6)) ^ 2 →
      ((privatePool n).filter (· ∣ M)).card ≤ n ^ 7 := by
  filter_upwards [Filter.eventually_ge_atTop (10 + 2 * A)] with n hn
  intro M hpos hM
  let S := (privatePool n).filter (· ∣ M)
  have hp {p : ℕ} (h : p ∈ S) : p.Prime :=
    (mem_privatePool.mp (Finset.mem_filter.mp h).1).1
  have hdvd : (∏ p ∈ S, p) ∣ M := Finset.prod_primes_dvd M
    (fun _ h ↦ (hp h).prime) (fun _ h ↦ (Finset.mem_filter.mp h).2)
  have hexp : n * 10 + A * n ^ 6 * 2 ≤ n ^ 7 := calc
    n * 10 + A * n ^ 6 * 2 ≤ n ^ 6 * 10 + A * n ^ 6 * 2 :=
      Nat.add_le_add_right (Nat.mul_le_mul_right 10 (Nat.le_self_pow (by decide) n)) _
    _ = (10 + 2 * A) * n ^ 6 := by ring
    _ ≤ n * n ^ 6 := Nat.mul_le_mul_right _ hn
    _ = n ^ 7 := (pow_succ' n 6).symm
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  calc
    2 ^ S.card = ∏ _p ∈ S, 2 := (Finset.prod_const _).symm
    _ ≤ ∏ p ∈ S, p := Finset.prod_le_prod' fun _ h ↦ (hp h).two_le
    _ ≤ M := Nat.le_of_dvd hpos hdvd
    _ ≤ n ^ 10 * (2 ^ (A * n ^ 6)) ^ 2 := hM
    _ ≤ (2 ^ n) ^ 10 * (2 ^ (A * n ^ 6)) ^ 2 :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left Nat.lt_two_pow_self.le 10)
    _ = 2 ^ (n * 10 + A * n ^ 6 * 2) := by simp only [pow_add, pow_mul]
    _ ≤ 2 ^ (n ^ 7) := Nat.pow_le_pow_right (by decide) hexp

end PC
