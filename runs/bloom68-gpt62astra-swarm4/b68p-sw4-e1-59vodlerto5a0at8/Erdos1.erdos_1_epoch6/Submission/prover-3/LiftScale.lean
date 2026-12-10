import FormalConjecturesUtil

/-!
# Choosing a lift scale

With the positive index `k = m + 1`, the choice `t = 2 ^ m + L` gives the exact offset
`t = 2 ^ (k - 1) + L`.
-/

namespace DSSCounter

open Filter
open scoped Topology

/-- One can take `2 ^ m + L` arbitrarily large while its `d`-th power is at most
twice that of `2 ^ m`. -/
lemma exists_liftScale (d L B : ℕ) :
    ∃ m : ℕ, B ≤ 2 ^ m + L ∧
      ((2 ^ m + L : ℕ) : ℝ) ^ d ≤ 2 * ((2 : ℝ) ^ m) ^ d := by
  have hzero : Tendsto (fun m : ℕ ↦ (L : ℝ) / 2 ^ m) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  have hone : Tendsto (fun m : ℕ ↦ (1 + (L : ℝ) / 2 ^ m) ^ d) atTop (𝓝 1) := by
    simpa using (hzero.const_add 1).pow d
  have hlarge : ∀ᶠ m : ℕ in atTop, B ≤ 2 ^ m :=
    (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two : (1 : ℕ) < 2)).eventually_ge_atTop B
  obtain ⟨m, hm, hratio⟩ := (hlarge.and (hone.eventually_le_const one_lt_two)).exists
  refine ⟨m, hm.trans (Nat.le_add_right _ _), ?_⟩
  have hfactor : (1 + (L : ℝ) / 2 ^ m) * 2 ^ m = 2 ^ m + L := by
    rw [add_mul, one_mul, div_mul_cancel₀ _ (by positivity)]
  simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, ← mul_pow, hfactor] using
    mul_le_mul_of_nonneg_right hratio (show 0 ≤ ((2 : ℝ) ^ m) ^ d by positivity)

end DSSCounter
