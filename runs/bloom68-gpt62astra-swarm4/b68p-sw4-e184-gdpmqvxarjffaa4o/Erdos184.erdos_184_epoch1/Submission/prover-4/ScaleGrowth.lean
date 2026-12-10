import Submission.OrderScale

/-! # Eventual growth bounds for the dyadic order scale -/
namespace EG184

/-- Two integer square roots compute the integer fourth root. -/
private theorem le_fourthRoot {a P : ℕ} : a ≤ P.sqrt.sqrt ↔ a ^ 4 ≤ P := by
  rw [Nat.le_sqrt', Nat.le_sqrt', ← Nat.pow_mul]

private theorem le_dyadic_fourthRoot (P : ℕ) : P ≤ 2 ^ (P.sqrt.sqrt * 4) := by
  let q := P.sqrt.sqrt
  have h : P < (q + 1) ^ 4 := lt_of_not_ge fun h =>
    Nat.not_succ_le_self q (le_fourthRoot.mpr h)
  calc
    P ≤ (q + 1) ^ 4 := h.le
    _ ≤ (2 ^ q) ^ 4 := Nat.pow_le_pow_left Nat.lt_two_pow_self _
    _ = 2 ^ (q * 4) := (Nat.pow_mul ..).symm

/-- Only `4 * 8 ≤ 1024` is needed from the choice of the fixed base. -/
private theorem admissible_le_fourthRoot {d P j : ℕ} (hd : 4 * 8 ≤ d)
    (hj : (200 ^ d : ℕ) ^ j ≤ P ^ 8) : 200 ^ j ≤ P.sqrt.sqrt := by
  apply le_fourthRoot.mpr
  apply (Nat.pow_le_pow_iff_left (by decide : 8 ≠ 0)).mp
  calc
    ((200 ^ j : ℕ) ^ 4) ^ 8 = (200 ^ j) ^ (4 * 8) := (Nat.pow_mul ..).symm
    _ ≤ (200 ^ j) ^ d := Nat.pow_le_pow_right (Nat.pow_pos (by decide)) hd
    _ = (200 ^ d : ℕ) ^ j := Nat.pow_right_comm 200 j d
    _ ≤ P ^ 8 := hj

/-- Absorb the constant factors and collect everything into a single power of `P`. -/
private theorem cost_le_root_power {P K N0 t q : ℕ} (h100 : 100 ≤ P) (hN0 : N0 + 1 ≤ P)
    (hK : 9 * K + 9 ≤ q) (ht : t ≤ q) :
    (N0 + (100 * (P ^ 8) ^ t) ^ K) * P ^ 8 ≤ P ^ (q ^ 2) := by
  have hp : 0 < P := by omega
  let X := (100 * (P ^ 8) ^ t) ^ K
  have hX : 0 < X := by dsimp only [X]; positivity
  calc
    (N0 + X) * P ^ 8 ≤ ((N0 + 1) * X) * P ^ 8 := by
      rw [Nat.succ_mul]
      exact Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.le_mul_of_pos_right _ hX) _)
    _ ≤ (P * (P * (P ^ 8) ^ t) ^ K) * P ^ 8 := by dsimp only [X]; gcongr
    _ = P ^ (1 + (1 + 8 * t) * K + 8) := by simp only [pow_add, pow_mul, pow_one]
    _ ≤ P ^ (q ^ 2) := by
      apply Nat.pow_le_pow_right hp
      calc
        1 + (1 + 8 * t) * K + 8 ≤ q + (q + 8 * q) * K + 8 * q := by gcongr <;> omega
        _ = (9 * K + 9) * q := by ring
        _ ≤ q ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_right q hK

/-- Uniform eventual domination for every admissible iteration depth `j`. -/
theorem scale_growth (K N0 : ℕ) : ∃ N : ℕ, ∀ n ≥ N, ∀ j : ℕ,
    (200 ^ 1024 : ℕ) ^ j ≤ (orderScale n) ^ 8 →
    (N0 + (100 * ((orderScale n) ^ 8) ^ (200 ^ j)) ^ K) * (orderScale n) ^ 8 ≤ n := by
  let B := 1024 + 9 * K + N0
  refine ⟨2 ^ (B ^ 4), ?_⟩
  intro n hn
  have hn0 : n ≠ 0 := (lt_of_lt_of_le (Nat.pow_pos (by decide : 0 < 2)) hn).ne'
  let P := orderScale n
  let q := P.sqrt.sqrt
  have hB : B ^ 4 ≤ P := ((Nat.le_log2 hn0).2 hn).trans (Nat.le_add_left ..)
  have hBP : B ≤ P := (Nat.le_pow (by decide : 0 < 4)).trans hB
  have hBq : B ≤ q := le_fourthRoot.mpr hB
  dsimp only [B] at hBP hBq
  -- The dyadic exponent costs `4*q³`, whereas `q⁴ ≤ P = 1024 + n.log2`.
  have hbudget : q * 4 * q ^ 2 ≤ n.log2 := by
    have hlow : q ^ 4 ≤ 1024 + n.log2 := le_fourthRoot.mp (le_rfl : q ≤ P.sqrt.sqrt)
    have h3 : q ≤ q ^ 3 := Nat.le_pow (by decide)
    have h5 := Nat.mul_le_mul_right (q ^ 3) (by omega : 5 ≤ q)
    nlinarith only [hlow, h3, h5, (show 1024 ≤ q by omega)]
  have h100 : 100 ≤ P := by omega
  have hN0 : N0 + 1 ≤ P := by omega
  have hK : 9 * K + 9 ≤ q := by omega
  intro j hj
  have ht : 200 ^ j ≤ q := admissible_le_fourthRoot (d := 1024) (by decide) hj
  calc
    _ ≤ P ^ (q ^ 2) := cost_le_root_power h100 hN0 hK ht
    _ ≤ (2 ^ (q * 4)) ^ (q ^ 2) := Nat.pow_le_pow_left (le_dyadic_fourthRoot P) _
    _ = 2 ^ (q * 4 * q ^ 2) := (Nat.pow_mul ..).symm
    _ ≤ 2 ^ n.log2 := Nat.pow_le_pow_right (by decide) hbudget
    _ ≤ n := Nat.log2_self_le hn0

/-- In particular, every fixed power of the scale is eventually at most the order. -/
theorem eventually_scale_pow (K : ℕ) : ∃ N : ℕ, ∀ n ≥ N, orderScale n ^ K ≤ n := by
  obtain ⟨N, hN⟩ := scale_growth K 0
  refine ⟨N, ?_⟩
  intro n hn
  have hp : 0 < orderScale n := by unfold orderScale; omega
  have h8 : 0 < orderScale n ^ 8 := Nat.pow_pos hp
  have hbase : orderScale n ≤ 100 * orderScale n ^ 8 :=
    (Nat.le_pow (by decide : 0 < 8)).trans (Nat.le_mul_of_pos_left _ (by decide))
  calc
    _ ≤ (100 * orderScale n ^ 8) ^ K := Nat.pow_le_pow_left hbase _
    _ ≤ (100 * orderScale n ^ 8) ^ K * orderScale n ^ 8 := Nat.le_mul_of_pos_right _ h8
    _ ≤ n := by
      simpa only [pow_zero, pow_one, Nat.zero_add] using hN n hn 0 (by rw [pow_zero]; exact h8)

end EG184
