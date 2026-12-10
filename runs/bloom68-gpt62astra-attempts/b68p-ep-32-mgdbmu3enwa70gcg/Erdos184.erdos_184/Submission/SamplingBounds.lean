import Submission.LocalDefs

/-!
# Bounds for the reserve sampler

For `q = k^8`, the probability that `k*q` coordinates all miss zero is at
most `1/k` by Bernoulli's inequality. Taking 200 times that many coordinates
makes the union bound work even over all the neighbor groups at all targets.
The other union bound uses at most `b^64` sets of 1024 prescribed edges.
-/

namespace Weighted184.Sampling

/-- Bernoulli's inequality in cardinal form (no division by a probability). -/
private theorem miss_bound {k q : ℕ} (hk : 0 < k) (hq : 0 < q) :
    k * (q - 1) ^ (k*q) ≤ q ^ (k*q) := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
  have hpos : 0 < k * (a+1) := by positivity
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  simp only [Nat.succ_sub_one, hn]
  calc
    k * a ^ (n+1) = k*a * a^n := by rw [pow_succ]; ac_rfl
    _ ≤ (n+1) * a^n := by
      apply Nat.mul_le_mul_right
      exact (Nat.mul_le_mul_left _ (Nat.le_succ _)).trans_eq hn
    _ ≤ a^(n+1) + (n+1) * a^n := Nat.le_add_left ..
    _ ≤ (a+1)^(n+1) := by
      simpa using pow_add_mul_le_add_pow (R := ℕ) (a := a) (b := 1)
        (Nat.zero_le _) (Nat.zero_le _) (n+1)

/-- This many distinct neighbors can be assigned to the groups of a target. -/
theorem groups_fit {k : ℕ} (hk : 16 ≤ k) : k^88 * (k * k^8 * 200) ≤ k^99 := by
  have h : 200 ≤ k^2 := le_trans (by decide : 200 ≤ 16^2) (Nat.pow_le_pow_left hk 2)
  calc
    _ ≤ k^88 * (k * k^8 * k^2) := by gcongr
    _ = _ := by ring

private theorem term_le_quarter {n a q m : ℕ} (hq : 0 < q)
    (h : 4*n*a^m ≤ q^m) : (n : ℚ≥0) * ((a : ℚ≥0) / q)^m ≤ 1/4 := by
  rw [div_pow, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num), one_mul]
  exact_mod_cast (show n*a^m*4 ≤ q^m by simpa [mul_comm, mul_left_comm, mul_assoc] using h)

set_option exponentiation.threshold 8192 in
/-- The missed-group and surviving-biclique densities have sum less than one. -/
theorem reserve_budget {k b i j : ℕ} (hk : 16 ≤ k) (hb : b ≤ 2*k^100)
    (hi : i ≤ b*k^88) (hj : j ≤ b^64) :
    (i : ℚ≥0) * (((k^8 - 1 : ℕ) : ℚ≥0) / (k^8 : ℕ)) ^ (k * k^8 * 200) +
      (j : ℚ≥0) * (1 / ((k^8 : ℕ) : ℚ≥0)) ^ 1024 < 1 := by
  have hk' : 0 < k := by omega
  have hq : 0 < k^8 := by positivity
  have hbk : b ≤ k^101 := calc
    b ≤ 2*k^100 := hb
    _ ≤ k*k^100 := Nat.mul_le_mul_right _ (by omega)
    _ = _ := (pow_succ' k 100).symm
  have h4 : 4 ≤ k := by omega
  have hI : 4*i ≤ k^200 := calc
    4*i ≤ k * (k^101 * k^88) := Nat.mul_le_mul h4 (hi.trans (Nat.mul_le_mul_right _ hbk))
    _ = k^190 := by ring
    _ ≤ k^200 := Nat.pow_le_pow_right hk' (by decide)
  have hJ : 4*j ≤ (k^8)^1024 := calc
    4*j ≤ k * (k^101)^64 := Nat.mul_le_mul h4 (hj.trans (Nat.pow_le_pow_left hbk _))
    _ = k ^ (101*64+1) := by rw [pow_succ' k (101*64), pow_mul]
    _ ≤ k ^ (8*1024) := Nat.pow_le_pow_right hk' (by decide)
    _ = _ := pow_mul ..
  have hpow := Nat.pow_le_pow_left (miss_bound hk' hq) 200
  rw [mul_pow, ← pow_mul, ← pow_mul] at hpow
  have hmiss := term_le_quarter hq ((Nat.mul_le_mul_right _ hI).trans hpow)
  have hfull := term_le_quarter (a := 1) (m := 1024) hq (by simpa using hJ)
  calc
    _ ≤ (1/4 : ℚ≥0) + 1/4 := add_le_add hmiss (by simpa using hfull)
    _ < 1 := by norm_num

end Weighted184.Sampling
