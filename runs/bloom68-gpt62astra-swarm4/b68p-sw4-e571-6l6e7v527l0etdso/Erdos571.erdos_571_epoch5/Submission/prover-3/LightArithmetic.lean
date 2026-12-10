import FormalConjecturesUtil

/-! # Absorbing the stage loss in a path count -/

namespace Erdos571.Routes

/-- A positive penalty large enough to absorb the loss from all `k` stages. -/
def stagePenalty (k L K : ℕ) : ℕ :=
  2 ^ (L + 1) * (k * (L + 1) * K ^ L + 1)

lemma stagePenalty_pos (k L K : ℕ) : 0 < stagePenalty k L K :=
  Nat.mul_pos (Nat.two_pow_pos _) (Nat.succ_pos _)

/-- The stage inequality preserves enough paths to bound `n * d ^ L` by `2 ^ (L + 1) * P`. -/
lemma path_many {n d L K k Q P : ℕ} (hd : 2 * L ≤ d) (hlow : n * (d - L) ^ L ≤ Q)
    (hstage : stagePenalty k L K * Q ≤ stagePenalty k L K * P + k * (L + 1) * n * (K * d) ^ L) :
    n * d ^ L ≤ 2 ^ (L + 1) * P := by
  have hcount : n * d ^ L ≤ 2 ^ L * Q := calc
    n * d ^ L ≤ n * (2 * (d - L)) ^ L :=
      Nat.mul_le_mul_left n (Nat.pow_le_pow_left (by omega) L)
    _ = 2 ^ L * (n * (d - L) ^ L) := by rw [Nat.mul_pow]; ac_rfl
    _ ≤ 2 ^ L * Q := Nat.mul_le_mul_left _ hlow
  let a := k * (L + 1) * K ^ L
  let c := (a + 1) * 2 ^ L
  have hc : 0 < c := Nat.mul_pos (Nat.succ_pos a) (Nat.two_pow_pos L)
  have hpen : stagePenalty k L K = c * 2 := by
    dsimp only [stagePenalty, c, a]
    rw [pow_succ]
    ac_rfl
  have hloss : k * (L + 1) * n * (K * d) ^ L ≤ c * Q := calc
    k * (L + 1) * n * (K * d) ^ L = a * (n * d ^ L) := by dsimp only [a]; rw [Nat.mul_pow]; ac_rfl
    _ ≤ (a + 1) * (2 ^ L * Q) := Nat.mul_le_mul (Nat.le_succ a) hcount
    _ = c * Q := (Nat.mul_assoc ..).symm
  have h : c * (2 * Q) ≤ c * (2 * P + Q) := by
    simpa only [hpen, Nat.mul_add, Nat.mul_assoc] using hstage.trans (Nat.add_le_add_left hloss _)
  have hcancel := Nat.le_of_mul_le_mul_left h hc
  have hQ : Q ≤ 2 * P := by omega
  calc
    n * d ^ L ≤ 2 ^ L * Q := hcount
    _ ≤ 2 ^ L * (2 * P) := Nat.mul_le_mul_left _ hQ
    _ = 2 ^ (L + 1) * P := by rw [pow_succ, Nat.mul_assoc]

end Erdos571.Routes
