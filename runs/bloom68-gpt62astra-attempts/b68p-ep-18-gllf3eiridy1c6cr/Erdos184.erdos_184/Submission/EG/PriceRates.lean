import Submission.EG.Basic

/-! # Integer rounding and rates for the sparse split

The threshold is rounded down. The bag is estimated using `t+1 ≤ 2*t`,
whereas the charge for peeled cycles uses the rounding in the opposite
direction: `n < 100*(lg n)^2*(t+1)`.
-/

namespace EG.Price

/-- Greedy long cycles have more than this many edges. -/
def threshold (n : ℕ) : ℕ := n / (100 * (lg n)^2)

private theorem denom_pos (n : ℕ) : 0 < 100 * (lg n)^2 := by
  dsimp [lg]; positivity

private theorem exp_bound (j : ℕ) : 100*(20+j+1)^2 ≤ 2^(20+j) := by
  induction j with
  | zero => decide
  | succ j ih =>
    calc
      _ ≤ 2 * (100*(20+j+1)^2) := by ring_nf; omega
      _ ≤ 2 * 2^(20+j) := Nat.mul_le_mul_left _ ih
      _ = _ := by rw [← pow_succ']; rfl

/-- The threshold is at least one throughout the large-order induction. -/
theorem threshold_pos {n : ℕ} (hn : 2^20 ≤ n) : 1 ≤ threshold n := by
  have hpos : n ≠ 0 := by omega
  have hk := (Nat.le_log2 hpos).2 hn
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le hk
  apply (Nat.one_le_div_iff (denom_pos n)).2
  apply le_trans _ (Nat.log2_self_le hpos)
  simpa only [lg, hj] using exp_bound j

/-- Duplicate vertices, including the possible extra vertex from rounding. -/
theorem bag_rate {n : ℕ} (ht : 1 ≤ threshold n) :
    (threshold n + 1) * (50*(lg n)^2) ≤ n := calc
  _ ≤ (2 * threshold n) * (50*(lg n)^2) := Nat.mul_le_mul_right _ (by omega)
  _ = threshold n * (100*(lg n)^2) := by ring
  _ ≤ n := Nat.div_mul_le_self ..

theorem bag_small {n : ℕ} (ht : 1 ≤ threshold n) : 20*(threshold n + 1) ≤ n := by
  have h : 0 < (lg n)^2 := pow_pos (Nat.succ_pos _) _
  calc
    _ = (threshold n + 1)*20 := Nat.mul_comm ..
    _ ≤ (threshold n + 1)*(50*(lg n)^2) := Nat.mul_le_mul_left _ (by omega)
    _ ≤ _ := bag_rate ht

/-- The integer piece count is at most `100*n/(lg n)^2` in the sparse case. -/
theorem piece_rate {e n : ℕ} (hs : e*(lg n)^4 < n^2) :
    e/(threshold n + 1) * (lg n)^2 ≤ 100*n := by
  have hn : 0 < n := by
    by_contra! h
    obtain rfl : n = 0 := by omega
    simp at hs
  let q := e / (threshold n + 1)
  have hq : q*(threshold n + 1) ≤ e := Nat.div_mul_le_self ..
  have ht : n ≤ (100*(lg n)^2)*(threshold n + 1) := (Nat.lt_mul_div_succ n (denom_pos n)).le
  apply Nat.le_of_mul_le_mul_right (c := n) _ hn
  calc
    (q*(lg n)^2)*n ≤ (q*(lg n)^2)*((100*(lg n)^2)*(threshold n + 1)) := Nat.mul_le_mul_left _ ht
    _ = 100*((q*(threshold n + 1))*(lg n)^4) := by ring
    _ ≤ 100*(e*(lg n)^4) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hq)
    _ ≤ (100*n)*n := by nlinarith only [hs.le]

end EG.Price
