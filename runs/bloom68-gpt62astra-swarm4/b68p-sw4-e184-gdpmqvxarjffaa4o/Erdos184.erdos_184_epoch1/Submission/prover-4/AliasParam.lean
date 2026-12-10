import FormalConjecturesUtil

/-! # Thresholds for cleaning a routed alias core

If at least half a core of order `k` survives preparation, the existing bound
`t^80 ≤ k` pays both sixteenth-power thresholds even after weakening its
inverse cut-density to `4*t`.
-/

namespace EG184

/-- Scalar handoff from a prepared core (`k ≤ 2*M`) to the standalone cleaner. -/
theorem alias_cleaner_thresholds {t k M : ℕ} (ht : 100 ≤ t) (hk : t ^ 80 ≤ k)
    (hhalf : k ≤ 2 * M) : (10 ^ 8) ^ 16 ≤ M ∧ (4 * t) ^ 16 ≤ M := by
  have hp : 0 < t := by omega
  have absorb {x : ℕ} (hx : x ≤ t ^ 4) : x ^ 16 ≤ M := by
    have h : 2 * x ^ 16 ≤ 2 * M := calc
      _ ≤ t * (t ^ 4) ^ 16 := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left hx 16)
      _ = t ^ 65 := by rw [← Nat.pow_mul]; exact (pow_succ' t 64).symm
      _ ≤ t ^ 80 := Nat.pow_le_pow_right hp (by decide)
      _ ≤ k := hk
      _ ≤ 2 * M := hhalf
    omega
  refine ⟨absorb ?_, absorb ?_⟩
  · calc
      (10 : ℕ) ^ 8 = (10 ^ 2) ^ 4 := Nat.pow_mul 10 2 4
      _ ≤ t ^ 4 := Nat.pow_le_pow_left ht _
  · calc
      4 * t ≤ t * t := Nat.mul_le_mul_right _ (by omega)
      _ = t ^ 2 := (pow_two t).symm
      _ ≤ t ^ 4 := Nat.pow_le_pow_right hp (by decide)

end EG184
