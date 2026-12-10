import Mathlib

/-! The number of blocks is chosen using the exponent alone. The integer
scale used after peeling is within a factor 16 of the average degree in the maximizing set. -/
namespace PP.PA
open Filter

/-- For `k` parts, a block together with the high vertices occupies at most
`3/k` of the maximizing set. Superlinearity pays for summing over the parts. -/
theorem exists_blocks {β : ℝ} (hb : 0 < β) :
    ∃ k : ℕ, 0 < k ∧ (k : ℝ) * (3 / (k : ℝ))^(1 + β) ≤ 1/4 := by
  have ht : Tendsto (fun n : ℕ => (n : ℝ)^β) atTop atTop :=
    (tendsto_rpow_atTop hb).comp tendsto_natCast_atTop_atTop
  obtain ⟨k,hk,hsize⟩ := ((eventually_ge_atTop 1).and
    (ht.eventually_ge_atTop (4 * (3 : ℝ)^(1+β)))).exists
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  refine ⟨k,hk,?_⟩
  rw [Real.div_rpow (by norm_num) hk'.le, Real.rpow_add hk', Real.rpow_one]
  have hpow := Real.rpow_pos_of_pos hk' β
  field_simp
  linarith only [hsize]

/-- Rounded-down degree for a dense core. In particular the rounding will
not change the multiplier `K` when the density coefficient is increased. -/
theorem floor_scale {a : ℝ} (ha : 16 ≤ a) :
    ∃ d : ℕ, (d : ℝ) ≤ a/8 ∧ a ≤ 16*(d : ℝ) := by
  refine ⟨⌊a/8⌋₊, Nat.floor_le (by linarith),?_⟩
  linarith [Nat.lt_floor_add_one (a/8)]

end PP.PA
