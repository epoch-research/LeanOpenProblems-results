import FormalConjecturesUtil

/-!
# A power law tested on the dyadic lower bound

Write `q = 2^k`, `n = 28 q²`. After division by `q³`, the lower bound for `f n`
tends to `28²/2`, whereas the model `c n^α` becomes `c 28^α q^(2α-3)`.
Nothing about `f` away from this subsequence is needed beyond the given equivalence.
-/

open Asymptotics Filter
open scoped Topology

namespace Compiler713.DyadicPower

private theorem scaled_power {q : ℝ} (hq : 0 < q) (α : ℝ) :
    (28 * q ^ 2) ^ α / q ^ 3 = 28 ^ α * q ^ (2 * α - 3) := by
  rw [Real.mul_rpow (by norm_num) (sq_nonneg q), Real.rpow_sub hq,
    ← Real.rpow_natCast_mul hq.le 2 α]
  norm_num [mul_div_assoc]

/-- The dyadic count forces at least exponent `3/2`. At the critical exponent
it gives the lower bound on the leading coefficient, retaining the factor `1/2` from the count. -/
theorem restriction {f : ℕ → ℕ} {α c : ℝ}
    (lower : ∀ k : ℕ, 6 ≤ k → 28 ^ 2 * (2 ^ k) ^ 2 * (2 ^ k - 1) ≤ 2 * f (28 * (2 ^ k) ^ 2))
    (hp : IsEquivalent atTop (fun n : ℕ ↦ (f n : ℝ)) (fun n ↦ c * (n : ℝ) ^ α))
    (hc : 0 < c) : 3 / 2 ≤ α ∧ (α = 3 / 2 → Real.sqrt 28 / 2 ≤ c) := by
  let q (k : ℕ) : ℝ := 2 ^ k
  let n (k : ℕ) : ℕ := 28 * (2 ^ k) ^ 2
  have hq (k) : 0 < q k := pow_pos (by norm_num) k
  have hn (k) : (n k : ℝ) = 28 * (q k) ^ 2 := by simp [n, q]
  have hqtop : Tendsto q atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hntop : Tendsto n atTop atTop := by
    apply (tendsto_natCast_atTop_iff (R := ℝ)).mp
    simp only [hn]
    exact ((tendsto_pow_atTop two_ne_zero).comp hqtop).const_mul_atTop (by norm_num)
  have hpos (k) : 0 < (n k : ℝ) ^ α := Real.rpow_pos_of_pos (by rw [hn]; positivity) _
  have hratio := (isEquivalent_iff_tendsto_one (.of_forall fun k ↦ (mul_pos hc (hpos k)).ne')).mp
    (hp.comp_tendsto hntop)
  have hnorm : Tendsto (fun k ↦ (f (n k) : ℝ) / (n k : ℝ) ^ α) atTop (𝓝 c) := by
    simpa only [Pi.div_apply, Function.comp_apply, div_mul_eq_div_div_swap, div_mul_cancel₀ _ hc.ne',
      one_mul] using hratio.mul_const c
  -- Compare the two sides divided by q³ whenever the remaining monomial has a finite limit.
  have compare {b : ℝ} (hb : Tendsto (fun k ↦ (q k) ^ (2 * α - 3)) atTop (𝓝 b)) :
      (28 : ℝ) ^ 2 / 2 ≤ c * 28 ^ α * b := by
    have hlow : Tendsto (fun k ↦ (28 : ℝ) ^ 2 / 2 * (1 - (q k)⁻¹)) atTop (𝓝 (28 ^ 2 / 2)) := by
      simpa only [Pi.inv_apply, sub_zero, mul_one] using
        (hqtop.inv_tendsto_atTop.const_sub 1).const_mul ((28 : ℝ) ^ 2 / 2)
    apply le_of_tendsto_of_tendsto hlow ((hnorm.mul_const ((28 : ℝ) ^ α)).mul hb)
    filter_upwards [eventually_ge_atTop 6] with k hk
    have hcount := (Nat.cast_le (α := ℝ)).mpr (lower k hk)
    have h1 : 1 ≤ (2 : ℕ)^k := one_le_pow₀ (by decide)
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub h1, Nat.cast_ofNat, Nat.cast_one] at hcount
    change (28 : ℝ) ^ 2 * (q k) ^ 2 * (q k - 1) ≤ 2 * (f (n k) : ℝ) at hcount
    calc
      _ = ((28 : ℝ) ^ 2 * (q k) ^ 2 * (q k - 1) / 2) / (q k) ^ 3 := by field_simp [(hq k).ne']
      _ ≤ (f (n k) : ℝ) / (q k) ^ 3 := by
        apply div_le_div_of_nonneg_right _ (pow_nonneg (hq k).le 3)
        linarith only [hcount]
      _ = _ := by
        rw [mul_assoc, ← scaled_power (hq k), ← hn]
        field_simp [(hpos k).ne']
  constructor
  · by_contra! h
    have hz := (tendsto_rpow_neg_atTop (show 0 < 3 - 2 * α by linarith)).comp hqtop
    have := compare (b := 0) (by simpa only [Function.comp_def, neg_sub] using hz)
    norm_num at this
  · rintro rfl
    have hcrit := compare (b := 1) (by norm_num)
    rw [mul_one, show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num,
      Real.rpow_add_one (by norm_num), ← Real.sqrt_eq_rpow] at hcrit
    apply le_of_mul_le_mul_right (a := Real.sqrt 28) _ (by positivity)
    nlinarith only [hcrit, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 28)]

end Compiler713.DyadicPower
