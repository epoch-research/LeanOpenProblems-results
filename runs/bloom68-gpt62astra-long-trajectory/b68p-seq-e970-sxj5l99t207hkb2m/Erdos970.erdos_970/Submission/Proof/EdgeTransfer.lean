import Submission.Proof.EdgeDiscrete
import Submission.Proof.EdgeTransferTail

/-! # From fixed-parameter prefix counts to Jacobsthal bounds

For target exponent `t = 2 + ε`, use the prefix estimate only at the fixed
`s = 2 + ε/2`. When `k ≤ m^(1/t)`, the tail budget in primary units is at
most `2 * log m / m^(1/s - 1/t)`, which tends to zero. Neither the prefix
constant nor its eventual threshold needs to be uniform as `s` approaches 2.
-/

namespace Erdos970.Research.Brun.Edge
open Filter

/-- The tail budget for `m^(1/t)` labels eventually fits inside *any*
positive multiple of `primaryUnit m`, provided `s < t`. -/
theorem eventually_tail_lt_primary {s t c : ℝ} (hs : 1 ≤ s) (hst : s < t) (hc : 0 < c) :
    ∀ᶠ x : ℝ in atTop, x ^ (1 / t) * (x / x ^ (1 / s) + 1) < c * primaryUnit x := by
  have hs₀ := zero_lt_one.trans_le hs
  have hgap := sub_pos.mpr (one_div_lt_one_div_of_lt hs₀ hst)
  have hsmall := (isLittleO_log_rpow_atTop hgap).tendsto_div_nhds_zero.eventually_lt_const
    (half_pos hc)
  filter_upwards [eventually_gt_atTop (1 : ℝ), hsmall] with x hx hδ
  have hx₀ := zero_lt_one.trans hx
  have hy := Real.rpow_pos_of_pos hx₀ (1 / s)
  have hu := Real.rpow_pos_of_pos hx₀ (1 / t)
  have hlog := Real.log_pos hx
  have hone : 1 ≤ x / x ^ (1 / s) := (one_le_div hy).mpr
    (Real.rpow_le_self_of_one_le hx.le ((div_le_one hs₀).mpr hs))
  change Real.log x / x ^ (1 / s - 1 / t) < c / 2 at hδ
  calc
    _ ≤ x ^ (1 / t) * (x / x ^ (1 / s) + x / x ^ (1 / s)) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl hone) hu.le
    _ = (2 * (Real.log x / x ^ (1 / s - 1 / t))) * primaryUnit x := by
      rw [Real.rpow_sub hx₀, primaryUnit]
      field_simp [hy.ne', hu.ne', hlog.ne']
      ring
    _ < _ := mul_lt_mul_of_pos_right (by linarith only [hδ]) (div_pos hx₀ hlog)

/-- A uniform-in-shift lower count for each *fixed* `s > 2` implies
`H(k) ≪_ε k^(2+ε)` for every positive real `ε` and all positive `k`. -/
theorem jacobsthal_rpow_of_prefix_lower
    (lower : ∀ (s : ℝ), 2 < s → ∃ c : ℝ, 0 < c ∧
      ∀ᶠ m : ℕ in Filter.atTop, ∀ a : ℤ, c * Edge.primaryUnit (m : ℝ) ≤
        ((liv (Nat.primesLE ⌊(m : ℝ) ^ (1 / s)⌋₊) 1 a m).card : ℝ)) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 0 < k →
      (uniformLength k : ℝ) ≤ C * (k : ℝ) ^ (2 + ε) := by
  intro ε hε
  let s := 2 + ε / 2
  let t := 2 + ε
  have hs : 2 < s := by dsimp only [s]; linarith
  have hst : s < t := by dsimp only [s, t]; linarith
  have ht : 0 < t := by linarith only [hs, hst]
  obtain ⟨c, hc, hprefix⟩ := lower s hs
  have htail := tendsto_natCast_atTop_atTop.eventually
    (eventually_tail_lt_primary (by linarith only [hs] : 1 ≤ s) hst hc)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hprefix.and htail)
  refine ⟨(N : ℝ) + 2, by positivity, fun k hk => ?_⟩
  -- Adding the common threshold handles even the finitely many small budgets.
  let m := N + ⌈(k : ℝ) ^ t⌉₊
  have hkpow : 1 ≤ (k : ℝ) ^ t := Real.one_le_rpow (by exact_mod_cast (show 1 ≤ k from hk)) ht.le
  have hm : (k : ℝ) ^ t ≤ (m : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_add_left ..))
  have hm₀ := zero_lt_one.trans_le (hkpow.trans hm)
  have hkm : (k : ℝ) ≤ (m : ℝ) ^ (1 / t) := calc
    _ = ((k : ℝ) ^ t) ^ (1 / t) := by rw [one_div, Real.rpow_rpow_inv k.cast_nonneg ht.ne']
    _ ≤ _ := Real.rpow_le_rpow (zero_le_one.trans hkpow) hm (by positivity)
  obtain ⟨hlower, hsmall⟩ := hN m (Nat.le_add_right ..)
  have hb : IntervalBound k m := by
    apply bound_of_prefix_gt_tail (z := (m : ℝ) ^ (1 / s)) (Real.rpow_pos_of_pos hm₀ _)
    intro a
    exact ((mul_le_mul_of_nonneg_right hkm (by positivity)).trans_lt hsmall).trans_le (hlower a)
  calc
    _ ≤ (m : ℝ) := by exact_mod_cast function_le_of_bound hb
    _ ≤ ((N : ℝ) + 2) * (k : ℝ) ^ t := by
      rw [show (m : ℝ) = (N : ℝ) + ⌈(k : ℝ) ^ t⌉₊ from Nat.cast_add ..]
      nlinarith only [Nat.ceil_lt_add_one (zero_le_one.trans hkpow), hkpow,
        mul_le_mul_of_nonneg_left hkpow (Nat.cast_nonneg N : 0 ≤ (N : ℝ))]

/-- Integral-power interface: set `ε = 1/j`, raise to the `j`th power,
and round the resulting constant upwards. All powers in the conclusion are
ordinary natural-number powers. -/
theorem jacobsthal_pow_of_prefix_lower
    (lower : ∀ (s : ℝ), 2 < s → ∃ c : ℝ, 0 < c ∧
      ∀ᶠ m : ℕ in Filter.atTop, ∀ a : ℤ, c * Edge.primaryUnit (m : ℝ) ≤
        ((liv (Nat.primesLE ⌊(m : ℝ) ^ (1 / s)⌋₊) 1 a m).card : ℝ)) :
    ∀ j : ℕ, 0 < j → ∃ C : ℕ, ∀ k : ℕ, 0 < k →
      uniformLength k ^ j ≤ C * k ^ (2 * j + 1) := by
  intro j hj
  have hjR : 0 < (j : ℝ) := by exact_mod_cast hj
  obtain ⟨A, -, hA⟩ := jacobsthal_rpow_of_prefix_lower lower (1 / (j : ℝ)) (by positivity)
  refine ⟨⌈A ^ j⌉₊, fun k hk => ?_⟩
  have he : (2 + 1 / (j : ℝ)) * (j : ℝ) = ((2 * j + 1 : ℕ) : ℝ) := by
    push_cast
    rw [add_mul, div_mul_cancel₀ _ hjR.ne']
  have hp : ((k : ℝ) ^ (2 + 1 / (j : ℝ))) ^ j = (k : ℝ) ^ (2 * j + 1 : ℕ) := by
    rw [← Real.rpow_mul_natCast k.cast_nonneg, he, Real.rpow_natCast]
  have hh := pow_le_pow_left₀ (Nat.cast_nonneg _) (hA k hk) j
  rw [mul_pow, hp] at hh
  exact_mod_cast hh.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil (A ^ j))
    (pow_nonneg k.cast_nonneg _))

end Erdos970.Research.Brun.Edge
