import Mathlib

/-!
# A logarithmic bound for the radial gcd sum

Majorize each gcd by the sum of its common divisors. After interchanging the
finite sums, a divisor `t` contributes `t` times the square of the reciprocal
sum over multiples of `t`.
-/

namespace Erdos970.Radial

open Finset

private theorem sum_inv_Icc_le (D : ℕ) :
    ∑ k ∈ Icc 1 D, (k : ℝ)⁻¹ ≤ 1 + Real.log D := by
  simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
    using harmonic_le_one_add_log D

/-- The reciprocal sum over positive multiples of `t` up to `D` is at most
`(1 + log D) / t`. -/
theorem sum_inv_multiples_le (D t : ℕ) (ht : 0 < t) :
    ∑ d ∈ (Icc 1 D).filter (t ∣ ·), (d : ℝ)⁻¹ ≤ (1 + Real.log D) / t := by
  -- Enlarge to all `t * k` with `1 ≤ k ≤ D` and sum in `k`.
  have hsub : (Icc 1 D).filter (t ∣ ·) ⊆ (Icc 1 D).image (t * ·) := by
    intro d hd
    obtain ⟨hd', k, rfl⟩ := mem_filter.mp hd
    obtain ⟨hpos, hle⟩ := mem_Icc.mp hd'
    exact mem_image.mpr ⟨k, mem_Icc.mpr ⟨Nat.pos_of_mul_pos_left hpos,
      (Nat.le_mul_of_pos_left k ht).trans hle⟩, rfl⟩
  calc
    _ ≤ ∑ d ∈ (Icc 1 D).image (t * ·), (d : ℝ)⁻¹ :=
      sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ = (∑ k ∈ Icc 1 D, (k : ℝ)⁻¹) / t := by
      rw [sum_image (mul_right_injective₀ ht.ne').injOn]
      simp only [Nat.cast_mul, mul_inv_rev, div_eq_mul_inv, sum_mul]
    _ ≤ _ := div_le_div_of_nonneg_right (sum_inv_Icc_le D) (Nat.cast_nonneg t)

/-- The double sum of `gcd(d,e)/(d*e)` up to `D` is bounded with constant one. -/
theorem gcd_sum_le_log_cube (D : ℕ) (hD : 0 < D) :
    (∑ d ∈ Icc 1 D, ∑ e ∈ Icc 1 D, (d.gcd e : ℝ) / ((d : ℝ) * e)) ≤
      (1 + Real.log D) ^ 3 := by
  let S := Icc 1 D
  let L := 1 + Real.log D
  let w (t d : ℕ) : ℝ := if t ∣ d then (d : ℝ)⁻¹ else 0
  have hw (t d : ℕ) : 0 ≤ w t d := by dsimp [w]; positivity
  have hL : 0 ≤ L := add_nonneg zero_le_one (Real.log_nonneg (Nat.one_le_cast.mpr hD))
  -- The summand indexed by `gcd d e` already equals the left side.
  have hpair (d e : ℕ) (hd : d ∈ S) :
      (d.gcd e : ℝ) / ((d : ℝ) * e) ≤ ∑ t ∈ S, (t : ℝ) * (w t d * w t e) := by
    obtain ⟨hd₁, hdD⟩ := mem_Icc.mp hd
    have hg : d.gcd e ∈ S := mem_Icc.mpr
      ⟨Nat.gcd_pos_of_pos_left e hd₁, (Nat.gcd_le_left e hd₁).trans hdD⟩
    calc
      _ = (d.gcd e : ℝ) * (w (d.gcd e) d * w (d.gcd e) e) := by
        simp [w, Nat.gcd_dvd_left, Nat.gcd_dvd_right, div_eq_mul_inv, mul_comm]
      _ ≤ _ := single_le_sum (fun t _ =>
        mul_nonneg (Nat.cast_nonneg t) (mul_nonneg (hw t d) (hw t e))) hg
  calc
    _ ≤ ∑ d ∈ S, ∑ e ∈ S, ∑ t ∈ S, (t : ℝ) * (w t d * w t e) :=
      sum_le_sum fun d hd => sum_le_sum fun e _ => hpair d e hd
    _ = ∑ d ∈ S, ∑ t ∈ S, ∑ e ∈ S, (t : ℝ) * (w t d * w t e) :=
      sum_congr rfl fun _ _ => sum_comm
    _ = ∑ t ∈ S, (t : ℝ) * (∑ d ∈ S, w t d) ^ 2 := by
      rw [sum_comm]
      simp_rw [sq, sum_mul_sum, mul_sum]
    _ ≤ ∑ t ∈ S, L ^ 2 * (t : ℝ)⁻¹ := by
      refine sum_le_sum fun t ht => ?_
      have ht₀ : 0 < t := (mem_Icc.mp ht).1
      have hsum : ∑ d ∈ S, w t d ≤ L / t := by
        simpa only [sum_filter, S, w, L] using sum_inv_multiples_le D t ht₀
      calc
        _ ≤ (t : ℝ) * (L / t) ^ 2 := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (sum_nonneg fun d _ => hw t d) hsum 2) (Nat.cast_nonneg t)
        _ = _ := by field_simp [show (t : ℝ) ≠ 0 by positivity]
    _ = L ^ 2 * ∑ t ∈ S, (t : ℝ)⁻¹ := (mul_sum ..).symm
    _ ≤ L ^ 2 * L := mul_le_mul_of_nonneg_left (sum_inv_Icc_le D) (pow_nonneg hL 2)
    _ = _ := (pow_succ L 2).symm

/-- The same bound after restricting either index to any subset of `[1,D]`. -/
theorem gcd_sum_le_log_cube_of_subset (D : ℕ) (hD : 0 < D) {S T : Finset ℕ}
    (hS : S ⊆ Icc 1 D) (hT : T ⊆ Icc 1 D) :
    (∑ d ∈ S, ∑ e ∈ T, (d.gcd e : ℝ) / ((d : ℝ) * e)) ≤ (1 + Real.log D) ^ 3 := by
  refine le_trans ?_ (gcd_sum_le_log_cube D hD)
  calc
    _ ≤ ∑ d ∈ S, ∑ e ∈ Icc 1 D, (d.gcd e : ℝ) / ((d : ℝ) * e) :=
      sum_le_sum fun _ _ => sum_le_sum_of_subset_of_nonneg hT fun _ _ _ => by positivity
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hS fun _ _ _ => by positivity

end Erdos970.Radial
