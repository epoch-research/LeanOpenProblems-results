import FormalConjecturesUtil
/-! # Convergence of the kth root and geometric bounds -/
open Filter
namespace Erdos138

/-- For integers, convergence of the `k`th root to infinity is exactly eventual domination of
all integral geometric sequences. The isolated value `k = 0` is immaterial. -/
theorem tendsto_root_iff_eventually_pow_le (W : ℕ → ℕ) :
    Tendsto (fun k : ℕ ↦ (W k : ℝ) ^ (1 / (k : ℝ))) atTop atTop ↔
    ∀ b : ℕ, ∀ᶠ k in atTop, b ^ k ≤ W k := by
  have hpow (b k : ℕ) (hk : 0 < k) :
      (b : ℝ) ≤ (W k : ℝ) ^ (1 / (k : ℝ)) ↔ b ^ k ≤ W k := by
    rw [one_div, Real.le_rpow_inv_iff_of_pos (by positivity) (by positivity) (by exact_mod_cast hk),
      Real.rpow_natCast]
    exact_mod_cast Iff.rfl
  constructor
  · intro h b
    filter_upwards [(tendsto_atTop.mp h (b : ℝ)), eventually_gt_atTop (0 : ℕ)] with k hb hk
    exact (hpow b k hk).1 hb
  · intro h
    apply tendsto_atTop.2
    intro x
    obtain ⟨b, hb⟩ := exists_nat_ge x
    filter_upwards [h b, eventually_gt_atTop (0 : ℕ)] with k hk hpos
    exact hb.trans ((hpow b k hpos).2 hk)

end Erdos138
