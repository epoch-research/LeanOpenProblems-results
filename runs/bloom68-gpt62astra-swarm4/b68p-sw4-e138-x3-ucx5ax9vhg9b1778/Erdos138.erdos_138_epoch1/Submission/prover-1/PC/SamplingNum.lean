import Submission.PC.KeyNum

/-! Numerical budgets for the three bit tables. The geometric cap on rows is
`2 ^ (2*A*k)`. Choose both alphabet sizes after fixing `A`; once `n` grows
these, and hence the divisors of all density quotas, are constants. -/

namespace PC

open Filter

/-- Alphabet size for a table allowed fewer than `k / D` changes per row. -/
def capSize (A D : ℕ) := (2 : ℕ) ^ (8 * D * (2 * A + 4))

def vSize (A : ℕ) := capSize A 256

def wSize (A : ℕ) := capSize A (256 * vSize A)

theorem capSize_two_le (A : ℕ) {D : ℕ} (hD : 0 < D) : 2 ≤ capSize A D := by
  have he : 0 < 8 * D * (2*A+4) := by positivity
  exact (pow_one (2 : ℕ)).ge.trans (Nat.pow_le_pow_right (by decide) he)

private theorem le_twice_floor {m q : ℕ} (hq : 0 < q) (hm : q ≤ m) :
    m ≤ 2 * q * (m / q) := by
  have h := Nat.lt_mul_div_succ m hq
  have hq' := Nat.div_pos hm hq
  have hd : m / q + 1 ≤ 2 * (m / q) := by omega
  calc
    _ ≤ q * (m / q + 1) := h.le
    _ ≤ q * (2 * (m / q)) := Nat.mul_le_mul_left _ hd
    _ = _ := by ring

/-- The stronger (conditioned table) cap budget also bounds the flat table test. -/
theorem cap_budget (A D : ℕ) (hD : 0 < D) : ∀ᶠ n : ℕ in atTop,
    (2 ^ (A * n ^ 16)) ^ 2 * 2 ^ (2 * n ^ 16 + 1) < capSize A D ^ (n ^ 16 / D / 2) := by
  filter_upwards [eventually_ge_atTop (D * 2)] with n hn
  let k := n ^ 16
  have hk : D * 2 ≤ k := hn.trans (Nat.le_self_pow (by decide) _)
  have hkp : 0 < k := lt_of_lt_of_le (by positivity) hk
  have hquot := le_twice_floor (by positivity : 0 < D * 2) hk
  change (2 ^ (A*k)) ^ 2 * 2 ^ (2*k+1) < capSize A D ^ (k / D / 2)
  rw [capSize, ← pow_mul, ← pow_mul, ← pow_add, Nat.div_div_eq_div_mul]
  apply Nat.pow_lt_pow_right (by decide)
  calc
    _ < (2*A+4)*k := by nlinarith only [hkp]
    _ ≤ (2*A+4) * (2 * (D*2) * (k / (D*2))) := Nat.mul_le_mul_left _ hquot
    _ ≤ 8 * D * (2*A+4) * (k / (D*2)) := by nlinarith only [Nat.zero_le (D * (2*A+4) * (k / (D*2)))]

/-- Enough slots per local quadratic block even at the largest private prime. -/
theorem local_budget (b : ℕ) (hb : 0 < b) : ∀ᶠ n : ℕ in atTop,
    4 * ((2 : ℕ) ^ n ^ 3) ^ 3 ≤ 2 ^ (n ^ 4 / (8*b)) := by
  filter_upwards [eventually_ge_atTop (40*b)] with n hn
  have hnp : 0 < n := lt_of_lt_of_le (by positivity) hn
  have hm : 1 ≤ n ^ 3 := Nat.pow_pos hnp
  rw [show 4 = (2 : ℕ) ^ 2 by decide, ← pow_mul, ← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  apply (Nat.le_div_iff_mul_le (by positivity)).2
  calc
    _ ≤ (5*n^3)*(8*b) := Nat.mul_le_mul_right _ (by omega)
    _ = (40*b)*n^3 := by ring
    _ ≤ n*n^3 := Nat.mul_le_mul_right _ hn
    _ = n^4 := (pow_succ' n 3).symm

/-- A short-fiber witness survives both cap-sized edits. -/
theorem short_edit_budget (k b : ℕ) :
    64 * (k / 256 + k / (256 * b)) ≤ k := by
  have h := Nat.div_mul_le_self k 256
  rw [← Nat.div_div_eq_div_mul]
  have hl := Nat.div_le_self (k/256) b
  omega

/-- A long-fiber witness survives the exact-address table. -/
theorem long_edit_budget (k L : ℕ) {b : ℕ} (hb : 0 < b) (hL : 8*b ≤ L) :
    6 * L * (k / (256*b)) ≤ k * (L / (8*b)) := by
  have hq := le_twice_floor (by positivity : 0 < 8*b) hL
  have hd := Nat.mul_div_le k (256*b)
  calc
    _ ≤ 6 * (2*(8*b)*(L/(8*b))) * (k/(256*b)) := by gcongr
    _ = (96*b*(k/(256*b))) * (L/(8*b)) := by ring
    _ ≤ k * (L/(8*b)) := Nat.mul_le_mul_right _ <| le_trans (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right b (by decide : 96 ≤ 256))) hd

end PC
