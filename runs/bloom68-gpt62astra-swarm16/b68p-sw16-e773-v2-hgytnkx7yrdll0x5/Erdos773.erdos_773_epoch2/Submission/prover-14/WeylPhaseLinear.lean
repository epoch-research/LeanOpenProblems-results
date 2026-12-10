import FormalConjecturesUtil

/-!
# Finite linear exponential sums on translated integer intervals

`Real.fourierChar t` uses positive turns `exp (2πit)`. We keep the first site of the
interval in the exact geometric-sum identity, and never divide by the chord length.
The inverse thus also covers integer slopes and steps with exactly vanishing residual.
-/

namespace Erdos773.Weyl

open Finset
open scoped BigOperators
noncomputable section

private theorem fourierChar_int_eq_one (k : ℤ) : Real.fourierChar (k : ℝ) = 1 := by
  rw [Real.fourierChar_apply', mul_comm _ (k : ℝ), Circle.exp_intCast_mul, Circle.exp_two_pi, one_zpow]

/-- The chord length of a turn is at least four times its distance to the nearest integer. -/
theorem fourierChar_chord_lower (α : ℝ) :
    4 * |α - round α| ≤ ‖(Real.fourierChar α : ℂ) - 1‖ := by
  let t := α - (round α : ℝ)
  have ht : |t| ≤ 1 / 2 := abs_sub_round α
  have hperiod : Real.fourierChar t = Real.fourierChar α := by
    rw [show t = α - (round α : ℝ) from rfl, AddChar.map_sub_eq_div, fourierChar_int_eq_one, div_one]
  have harg : |Real.pi * t| ≤ Real.pi / 2 := by
    rw [abs_mul, abs_of_pos Real.pi_pos]; linarith only [mul_le_mul_of_nonneg_left ht Real.pi_pos.le]
  have hs := Real.mul_abs_le_abs_sin harg
  rw [abs_mul, abs_of_pos Real.pi_pos, ← mul_assoc, div_mul_cancel₀ _ Real.pi_ne_zero] at hs
  change 4 * |t| ≤ _
  rw [← hperiod, Real.fourierChar_apply, mul_comm _ Complex.I, Complex.norm_exp_I_mul_ofReal_sub_one,
    show 2 * Real.pi * t / 2 = Real.pi * t by ring, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith only [hs]

/-- Geometric sum with both endpoints retained. Valid for negative endpoints, an empty
interval (`n=0`), and an integral slope (`q=1`). -/
theorem linearPhase_Icc_geom (l u : ℤ) (c α : ℝ) :
    (∑ z ∈ Icc l u, (Real.fourierChar (c + α * (z : ℝ)) : ℂ)) * ((Real.fourierChar α : ℂ) - 1) =
      (Real.fourierChar (c + α * (l : ℝ)) : ℂ) * ((Real.fourierChar α : ℂ) ^ (u + 1 - l).toNat - 1) := by
  let q : ℂ := Real.fourierChar α
  let n := (u + 1 - l).toNat
  have he : (∑ z ∈ Icc l u, (Real.fourierChar (c + α * (z : ℝ)) : ℂ)) =
      (Real.fourierChar (c + α * (l : ℝ)) : ℂ) * ∑ j ∈ range n, q ^ j := by
    rw [Int.Icc_eq_finset_map, sum_map, mul_sum]
    apply sum_congr rfl; intro j _
    simp only [Function.Embedding.trans_apply, Nat.castEmbedding_apply, addLeftEmbedding_apply, Int.cast_add, Int.cast_natCast]
    rw [show c + α * ((l : ℝ) + j) = (c + α * l) + j • α by rw [nsmul_eq_mul]; ring,
      AddChar.map_add_eq_mul, AddChar.map_nsmul_eq_pow, Circle.coe_mul, Circle.coe_pow]
  rw [he, mul_assoc, geom_sum_mul]

/-- Direct sharp-constant product bound. No division or nondegeneracy assumption. -/
theorem linearPhase_Icc_mul_dist (l u : ℤ) (c α : ℝ) :
    ‖∑ z ∈ Icc l u, (Real.fourierChar (c + α * (z : ℝ)) : ℂ)‖ * (4 * |α - round α|) ≤ 2 := by
  calc
    _ ≤ _ * ‖(Real.fourierChar α : ℂ) - 1‖ := mul_le_mul_of_nonneg_left (fourierChar_chord_lower α) (norm_nonneg _)
    _ = ‖(Real.fourierChar α : ℂ) ^ (u + 1 - l).toNat - 1‖ := by
      rw [← norm_mul, linearPhase_Icc_geom, norm_mul, Circle.norm_coe, one_mul]
    _ ≤ _ := (norm_sub_le _ _).trans (by norm_num [Circle.norm_coe])

/-- A large linear exponential sum gives an integer within `1/(2 δ H)` of the slope.
`H` is the enclosing width: one may use an arbitrarily shortened or translated `Icc l u`.
In fact its cardinality need not be supplied as a hypothesis at all. -/
theorem linearPhase_Icc_inverse (l u : ℤ) (c α : ℝ) {δ H : ℝ} (hδ : 0 < δ) (hH : 0 < H)
    (hbig : δ * H ≤ ‖∑ z ∈ Icc l u, (Real.fourierChar (c + α * (z : ℝ)) : ℂ)‖) :
    ∃ k : ℤ, |α - k| ≤ (1 / 2) / (δ * H) := by
  refine ⟨round α, (le_div_iff₀ (mul_pos hδ hH)).mpr ?_⟩
  have h := (mul_le_mul_of_nonneg_right hbig (show 0 ≤ 4 * |α - round α| by positivity)).trans
    (linearPhase_Icc_mul_dist l u c α)
  linarith only [h]

/-- The zero-intercept form returned by `interval_large_of_goodShift`. -/
theorem interval_linear_near_int {l u : ℤ} {α δ H : ℝ} (hδ : 0 < δ) (hH : 0 < H)
    (hbig : δ * H ≤ ‖∑ z ∈ Icc l u, (Real.fourierChar (α * (z : ℝ)) : ℂ)‖) :
    ∃ k : ℤ, |α - k| ≤ (1 / 2) / (δ * H) :=
  linearPhase_Icc_inverse l u 0 α hδ hH (by simpa only [zero_add] using hbig)

end
end Erdos773.Weyl
