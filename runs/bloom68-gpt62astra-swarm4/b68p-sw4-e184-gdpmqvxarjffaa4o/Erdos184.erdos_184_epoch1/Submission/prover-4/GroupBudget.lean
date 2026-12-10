import FormalConjecturesUtil

/-! # Numeric budget for group routing -/

namespace EG184.GroupRoute

/-- With cap `k / s + 1`, a total charge `a` of scaled size `a * s² ≤ k²`
contributes at most `k` after division by the cap and scaling by `s`. -/
private theorem scaled_div_cap {a s k : ℕ} (hs : 0 < s) (hk : 0 < k)
    (ha : a * s ^ 2 ≤ k ^ 2) : a / (k / s + 1) * s ≤ k := by
  let cap := k / s + 1
  have hcover : k ≤ s * cap := (Nat.lt_mul_div_succ k hs).le
  refine Nat.le_of_mul_le_mul_right (c := k) ?_ hk
  calc
    a / cap * s * k ≤ a / cap * s * (s * cap) := Nat.mul_le_mul_left _ hcover
    _ = (a / cap * cap) * s ^ 2 := by rw [pow_two]; ac_rfl
    _ ≤ a * s ^ 2 := Nat.mul_le_mul_right _ (Nat.div_mul_le_self a cap)
    _ ≤ k ^ 2 := ha
    _ = k * k := pow_two k

/-- The edge-degree loss, saturated vertices, and group exclusions fit within the order budget. -/
theorem group_budget {k n t N q : ℕ} (ht : 100 ≤ t) (hsize : (100 * t) ^ 100 ≤ k)
    (hkn : k ≤ 2 * n) (hI : t ^ 80 * N ≤ k ^ 2) (hq : q * t ^ 24 ≤ 2 * k) :
    4 * (2 * t) * (2 * (k / t ^ 4 + 1 + k / t ^ 20) +
      (N * (8 * t + 1)) / (k / t ^ 4 + 1) + q * (8 * t + 3)) ≤ n := by
  have ht0 : 0 < t := lt_of_lt_of_le (by decide : 0 < 100) ht
  have hs : 0 < t ^ 4 := pow_pos ht0 _
  have hk4 : t ^ 4 ≤ k := calc
    _ ≤ t ^ 100 := Nat.pow_le_pow_right ht0 (by decide)
    _ ≤ (100 * t) ^ 100 := Nat.pow_le_pow_left (Nat.le_mul_of_pos_left t (by decide)) _
    _ ≤ k := hsize
  have hscale : 144 * t ≤ t ^ 4 := calc
    _ ≤ t ^ 3 * t := Nat.mul_le_mul_right t
      ((by decide : 144 ≤ 100 ^ 3).trans (Nat.pow_le_pow_left ht 3))
    _ = _ := (pow_succ t 3).symm
  let cap := k / t ^ 4 + 1
  have hdeg : (cap + k / t ^ 20) * t ^ 4 ≤ 3 * k := by
    have h4 := Nat.div_mul_le_self k (t ^ 4)
    have h20 : k / t ^ 20 * t ^ 4 ≤ k :=
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right ht0 (by decide : 4 ≤ 20))).trans
        (Nat.div_mul_le_self _ _)
    dsimp only [cap]
    rw [add_mul, add_one_mul]
    omega
  have hN : (N * (8 * t + 1) / cap) * t ^ 4 ≤ k := by
    apply scaled_div_cap hs (hs.trans_le hk4)
    calc
      _ ≤ (N * t ^ 4) * (t ^ 4) ^ 2 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left N (by omega : 8 * t + 1 ≤ t ^ 4))
      _ = t ^ 12 * N := by ring
      _ ≤ t ^ 80 * N := Nat.mul_le_mul_right N (Nat.pow_le_pow_right ht0 (by decide))
      _ ≤ k ^ 2 := hI
  have hgroup : q * (8 * t + 3) * t ^ 4 ≤ 2 * k := calc
    _ ≤ (q * t ^ 4) * t ^ 4 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left q (by omega : 8 * t + 3 ≤ t ^ 4))
    _ = q * t ^ 8 := by ring
    _ ≤ q * t ^ 24 := Nat.mul_le_mul_left q (Nat.pow_le_pow_right ht0 (by decide))
    _ ≤ 2 * k := hq
  let cost := 2 * (cap + k / t ^ 20) + N * (8 * t + 1) / cap + q * (8 * t + 3)
  have hcost : cost * t ^ 4 ≤ 9 * k := by
    dsimp only [cost]
    rw [add_mul, add_mul, mul_assoc 2]
    omega
  change 4 * (2 * t) * cost ≤ n
  refine Nat.le_of_mul_le_mul_right (c := t ^ 4) ?_ hs
  calc
    _ = 4 * (2 * t) * (cost * t ^ 4) := Nat.mul_assoc ..
    _ ≤ 4 * (2 * t) * (9 * (2 * n)) :=
      Nat.mul_le_mul_left _ (hcost.trans (Nat.mul_le_mul_left 9 hkn))
    _ = n * (144 * t) := by ring
    _ ≤ n * t ^ 4 := Nat.mul_le_mul_left n hscale

end EG184.GroupRoute
