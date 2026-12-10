import Mathlib

/-! # Natural-number estimates for the dense reduction -/

namespace Erdos184

/-- The largest `q` with `q ^ 100 ≤ n`. -/
def denseQ (n : ℕ) : ℕ := Nat.nthRoot 100 n

theorem le_denseQ_iff {a n : ℕ} : a ≤ denseQ n ↔ a ^ 100 ≤ n :=
  Nat.le_nthRoot_iff (by decide : 100 ≠ 0)

/-- At `q ≥ 200`, a step from `q` to `q + 1` at most doubles the hundredth power.
Compare `(q + 1) / q` with the fixed ratio `201 / 200`, clearing denominators. -/
private theorem succ_pow_le_twice {q : ℕ} (hq : 200 ≤ q) :
    (q + 1) ^ 100 ≤ 2 * q ^ 100 := by
  have hscale : 200 * (q + 1) ≤ 201 * q := by omega
  have hnum : (201 : ℕ) ^ 100 ≤ 2 * 200 ^ 100 := by decide
  apply Nat.le_of_mul_le_mul_left (c := 200 ^ 100) _ (Nat.pow_pos (by decide : 0 < 200))
  calc
    200 ^ 100 * (q + 1) ^ 100 = (200 * (q + 1)) ^ 100 := (mul_pow ..).symm
    _ ≤ (201 * q) ^ 100 := Nat.pow_le_pow_left hscale _
    _ = 201 ^ 100 * q ^ 100 := mul_pow ..
    _ ≤ (2 * 200 ^ 100) * q ^ 100 := Nat.mul_le_mul_right _ hnum
    _ = 200 ^ 100 * (2 * q ^ 100) := by rw [mul_comm 2 (200 ^ 100), mul_assoc]

/-- After the base case `1024 = 2 ^ 10`, the left side grows by at most a factor of two
per step, while the right side doubles. -/
private theorem twice_pow_lt_two_pow {q : ℕ} (hq : 1024 ≤ q) : 2 * q ^ 100 < 2 ^ q := by
  induction q, hq using Nat.le_induction with
  | base =>
    change 2 * (2 ^ 10) ^ 100 < 2 ^ (1024 : ℕ)
    rw [← pow_mul, ← pow_succ', Nat.pow_lt_pow_iff_right (by decide : 1 < 2)]
    decide
  | succ q hq ih =>
    calc
      2 * (q + 1) ^ 100 ≤ 2 * (2 * q ^ 100) :=
        Nat.mul_le_mul_left _ (succ_pow_le_twice (by omega))
      _ < 2 * 2 ^ q := Nat.mul_lt_mul_of_pos_left ih (by decide)
      _ = 2 ^ (q + 1) := (pow_succ' ..).symm

/-- All boundary estimates for the canonical choice of `q`. -/
theorem denseQ_bounds {n : ℕ} (hq : 1024 ≤ denseQ n) :
    denseQ n ^ 100 ≤ n ∧ n ≤ 2 * denseQ n ^ 100 ∧ n.log2 + 1 ≤ denseQ n := by
  have h1 : denseQ n ^ 100 ≤ n := le_denseQ_iff.mp le_rfl
  have hsucc : n < (denseQ n + 1) ^ 100 := Nat.lt_pow_nthRoot_add_one (by decide) n
  have h2 := hsucc.le.trans (succ_pow_le_twice (by omega))
  have hpos : 0 < denseQ n := by omega
  have hn : n ≠ 0 := ((Nat.pow_pos hpos).trans_le h1).ne'
  exact ⟨h1, h2, Nat.succ_le_of_lt <| (Nat.log2_lt hn).2 (h2.trans_lt (twice_pow_lt_two_pow hq))⟩

/-- Every sufficiently large `n` has a hundredth-power scale above a prescribed threshold,
with room for the logarithmic loss. One can take `N = (max Q 1024) ^ 100`. -/
theorem dense_q_boundary (Q : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ q ≥ Q, q ^ 100 ≤ n ∧ n ≤ 2 * q ^ 100 ∧ n.log2 + 1 ≤ q := by
  refine ⟨(max Q 1024) ^ 100, ?_⟩
  intro n hn
  have hq : max Q 1024 ≤ denseQ n := le_denseQ_iff.mpr hn
  exact ⟨denseQ n, (le_max_left ..).trans hq, denseQ_bounds ((le_max_right ..).trans hq)⟩

/-- Transfer the minimum-degree hypothesis onto the integer scale `q`. -/
theorem hqdegree {n q d : ℕ} (hd : n ^ 99 ≤ d ^ 100) (hn : q ^ 100 ≤ n) : q ^ 99 ≤ d := by
  apply (Nat.pow_le_pow_iff_left (by decide : 100 ≠ 0)).mp
  rw [Nat.pow_right_comm q 99 100]
  exact (Nat.pow_le_pow_left hn 99).trans hd

/-- The cluster count, logarithmically weighted exceptional vertex counts, and exceptional
edge count simultaneously satisfy the required bounds. -/
theorem dense_error_numbers {n q d k z₀ z₁ e : ℕ} (hq : 10000 ≤ q) (h1 : q ^ 100 ≤ n)
    (h2 : n ≤ 2 * q ^ 100) (hlog : n.log2 + 1 ≤ q) (hd : q ^ 99 ≤ d)
    (hk : q ^ 96 * k ≤ n) (hz0 : d * z₀ ≤ 2 * q ^ 96 * (n * n.log2))
    (hz1 : q ^ 30 * z₁ ≤ 2 * k ^ 2 * (200 * n)) (he : e ≤ 2 * k ^ 2 * q ^ 50) :
    k ≤ 2 * q ^ 4 ∧ z₀ * (n.log2 + 1) ≤ n ∧ z₁ * (n.log2 + 1) ≤ n ∧ e ≤ n := by
  have hpos : 0 < q := by omega
  have hk' : k ≤ 2 * q ^ 4 := by
    apply Nat.le_of_mul_le_mul_left (c := q ^ 96) _ (Nat.pow_pos hpos)
    calc
      q ^ 96 * k ≤ 2 * q ^ 100 := hk.trans h2
      _ = q ^ 96 * (2 * q ^ 4) := by ring
  have absorb {a r : ℕ} (ha : a ≤ 10000) (hr : 0 < r) : a ≤ q ^ r :=
    (ha.trans hq).trans (Nat.le_pow hr)
  refine ⟨hk', ?_, ?_, ?_⟩
  · have hlog' : n.log2 ≤ q := (Nat.le_succ _).trans hlog
    have htwo : 2 ≤ q := by omega
    apply Nat.le_of_mul_le_mul_left (c := q ^ 99) _ (Nat.pow_pos hpos)
    calc
      q ^ 99 * (z₀ * (n.log2 + 1)) = (q ^ 99 * z₀) * (n.log2 + 1) := (mul_assoc ..).symm
      _ ≤ (d * z₀) * q := by gcongr
      _ ≤ (2 * q ^ 96 * (n * n.log2)) * q := Nat.mul_le_mul_right _ hz0
      _ ≤ (q * q ^ 96 * (n * q)) * q := by gcongr
      _ = q ^ 99 * n := by ring
  · apply Nat.le_of_mul_le_mul_left (c := q ^ 30) _ (Nat.pow_pos hpos)
    calc
      q ^ 30 * (z₁ * (n.log2 + 1)) = (q ^ 30 * z₁) * (n.log2 + 1) := (mul_assoc ..).symm
      _ ≤ (2 * k ^ 2 * (200 * n)) * q := Nat.mul_le_mul hz1 hlog
      _ ≤ (2 * (2 * q ^ 4) ^ 2 * (200 * n)) * q := by gcongr
      _ = 1600 * q ^ 9 * n := by ring
      _ ≤ q ^ 21 * q ^ 9 * n :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (absorb (by decide) (by decide)))
      _ = q ^ 30 * n := by ring
  · calc
      e ≤ 2 * k ^ 2 * q ^ 50 := he
      _ ≤ 2 * (2 * q ^ 4) ^ 2 * q ^ 50 := by gcongr
      _ = 8 * q ^ 58 := by ring
      _ ≤ q ^ 42 * q ^ 58 := Nat.mul_le_mul_right _ (absorb (by decide) (by decide))
      _ = q ^ 100 := by ring
      _ ≤ n := h1

end Erdos184
