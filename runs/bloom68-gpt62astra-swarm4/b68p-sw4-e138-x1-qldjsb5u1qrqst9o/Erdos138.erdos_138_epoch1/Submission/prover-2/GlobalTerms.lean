import FormalConjecturesUtil

/-!
# A dyadic bias for the global error term
-/

namespace AP138.Numeric

open Filter

/-- Choose one dyadic bias uniformly for all sufficiently large `k` and all
`N ≤ 2 ^ (C * k)`. The decay exponent `k / s` is natural division. -/
theorem choose_bias (C s : ℕ) (hs : 0 < s) :
    ∃ u : ℕ, 2 ≤ u ∧ ∀ᶠ k : ℕ in atTop, ∀ N : ℕ, N ≤ 2 ^ (C * k) →
      (N : ℝ) ^ 2 * 2 ^ k * (1 / (u : ℝ)) ^ (k / s) < 1 / 2 := by
  let e := (2 * C + 3) * (2 * s)
  have he : 0 < e := by dsimp [e]; positivity
  refine ⟨2 ^ e, Nat.le_self_pow he.ne' 2, ?_⟩
  filter_upwards [eventually_ge_atTop (2 * s)] with k hk N hN
  have hfloor : k ≤ 2 * s * (k / s) := by
    have h := Nat.lt_mul_div_succ k hs
    rw [Nat.mul_add, Nat.mul_one] at h
    rw [Nat.mul_assoc]
    omega
  have hexp : C * k * 2 + k + 1 < e * (k / s) := calc
    C * k * 2 + k + 1 < (2 * C + 3) * k := by nlinarith only [hs, hk]
    _ ≤ (2 * C + 3) * (2 * s * (k / s)) := Nat.mul_le_mul_left _ hfloor
    _ = e * (k / s) := (Nat.mul_assoc ..).symm
  have hnat : N ^ 2 * 2 ^ k * 2 < (2 ^ e) ^ (k / s) := calc
    N ^ 2 * 2 ^ k * 2 ≤ (2 ^ (C * k)) ^ 2 * 2 ^ k * 2 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hN 2))
    _ = 2 ^ (C * k * 2 + k + 1) := by
      rw [pow_succ 2 (C * k * 2 + k), pow_add 2 (C * k * 2) k, pow_mul 2 (C * k) 2]
    _ < 2 ^ (e * (k / s)) := Nat.pow_lt_pow_right (by decide) hexp
    _ = (2 ^ e) ^ (k / s) := pow_mul ..
  rw [one_div_pow, mul_one_div, div_lt_div_iff₀ (by positivity) (by norm_num), one_mul]
  exact_mod_cast hnat

end AP138.Numeric
