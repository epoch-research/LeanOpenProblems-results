import Submission.GPY.SiegelSmoothedResidue

/-!
# A quantitative positive residue estimate

A fixed polynomial contour scale makes the left-line error smaller than half
the positive contribution of the coefficient at one.  This gives an
explicit lower bound for a product of at most three nonprincipal `L(1)`
values whenever the regular value at `β` is nonpositive.
-/

open Complex Real Filter Finset Set MeasureTheory intervalIntegral
open scoped ComplexOrder Topology BigOperators
set_option maxHeartbeats 15000000
namespace GPY.SiegelPositiveResidue
open GPY.SiegelContourPointwise GPY.SiegelContourLines GPY.SiegelSmoothedResidue
open GPY.SiegelCharacterProduct

/-- The positive contribution of the coefficient at one. -/
noncomputable def weightFloor : ℝ := (1 / 2 : ℝ) ^ 8 / 40320

theorem weightFloor_pos : 0 < weightFloor := by norm_num [weightFloor]

/-- A fixed, deliberately conservative scale constant. -/
noncomputable def scaleConstant : ℝ := 2 + contourConstant / weightFloor

theorem scaleConstant_ge_two : 2 ≤ scaleConstant := by
  unfold scaleConstant
  have h : 0 ≤ contourConstant / weightFloor := div_nonneg contourConstant_pos.le weightFloor_pos.le
  linarith

theorem contourConstant_div_scale_le_weight : contourConstant / scaleConstant ≤ weightFloor := by
  have hK : 0 < scaleConstant := by have := scaleConstant_ge_two; linarith
  apply (div_le_iff₀ hK).2
  unfold scaleConstant
  have heq : weightFloor * (contourConstant / weightFloor) = contourConstant := by
    field_simp [weightFloor_pos.ne']
  nlinarith [weightFloor_pos]

/-- Raising the contour scale to power 64 turns the left-line exponent
`3/4 - β` into at least an eighth-power saving. -/
theorem scale_power_left_le (β v : ℝ) (hβ : 7 / 8 < β) (hv : 1 ≤ v) :
    (v ^ (64 : ℕ)) ^ leftLine β ≤ (v ^ (8 : ℕ))⁻¹ := by
  have hvp : 0 < v := by linarith
  have hx : 1 ≤ v ^ (64 : ℕ) := one_le_pow₀ hv
  have hline : leftLine β ≤ -(1 / 8 : ℝ) := by dsimp [leftLine]; linarith
  calc
    _ ≤ (v ^ (64 : ℕ)) ^ (-(1 / 8 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hx hline
    _ = (v ^ ((64 : ℝ) * (-(1 / 8 : ℝ)))) := by
      rw [Real.rpow_mul hvp.le]
      rw [show v ^ (64 : ℝ) = v ^ (64 : ℕ) by simpa only [Nat.cast_ofNat] using Real.rpow_natCast v 64]
    _ = (v ^ (-(8 : ℝ))) := by norm_num
    _ = (v ^ (8 : ℕ))⁻¹ := by
      rw [Real.rpow_neg hvp.le]
      rw [show v ^ (8 : ℝ) = v ^ (8 : ℕ) by simpa only [Nat.cast_ofNat] using Real.rpow_natCast v 8]

/-- The remaining conductor powers are dominated by the fixed scale. -/
theorem conductor_saving_le_inv_scale (q : ℕ) [NeZero q] :
    (q : ℝ) ^ 6 / (scaleConstant * (q : ℝ)) ^ (8 : ℕ) ≤ scaleConstant⁻¹ := by
  have hq : (1 : ℝ) ≤ q := by
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (NeZero.ne q))
  have hK : 1 ≤ scaleConstant := by have := scaleConstant_ge_two; linarith
  have hKp : 0 < scaleConstant := by linarith
  have hqp : (0 : ℝ) < q := by linarith
  have hKpow : scaleConstant ≤ scaleConstant ^ (8 : ℕ) := by
    simpa using (pow_le_pow_right₀ hK (show 1 ≤ 8 by norm_num))
  have hqpow : (q : ℝ) ^ 6 ≤ (q : ℝ) ^ 8 :=
    pow_le_pow_right₀ hq (by norm_num)
  have hprod : scaleConstant * (q : ℝ) ^ 6 ≤
      (scaleConstant * (q : ℝ)) ^ (8 : ℕ) := by
    rw [mul_pow]
    exact mul_le_mul hKpow hqpow (by positivity) (by positivity)
  rw [← one_div]
  exact (div_le_div_iff₀ (pow_pos (mul_pos hKp hqp) _) hKp).2 (by simpa [mul_comm] using hprod)

/-- At the prescribed polynomial scale, the whole left-contour error is at
most half of the positive `n=1` contribution. -/
theorem left_error_le_half_weight (q : ℕ) [NeZero q] (β : ℝ) (hβ : 7 / 8 < β) :
    contourConstant * (q : ℝ) ^ 6 *
        ((scaleConstant * (q : ℝ)) ^ (64 : ℕ)) ^ leftLine β / 2 ≤ weightFloor / 2 := by
  have hq : (1 : ℝ) ≤ q := by
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (NeZero.ne q))
  have hK : 1 ≤ scaleConstant := by have := scaleConstant_ge_two; linarith
  have hv : 1 ≤ scaleConstant * (q : ℝ) := by
    nlinarith [mul_nonneg (show 0 ≤ scaleConstant - 1 by linarith) (show 0 ≤ (q : ℝ) - 1 by linarith)]
  have hpow := scale_power_left_le β (scaleConstant * (q : ℝ)) hβ hv
  have hsave := conductor_saving_le_inv_scale q
  have hc : 0 ≤ contourConstant := contourConstant_pos.le
  have hqpow : 0 ≤ (q : ℝ) ^ 6 := by positivity
  have hmain : contourConstant * (q : ℝ) ^ 6 *
      ((scaleConstant * (q : ℝ)) ^ (64 : ℕ)) ^ leftLine β ≤ weightFloor := by
    calc
      _ ≤ contourConstant * (q : ℝ) ^ 6 *
          ((scaleConstant * (q : ℝ)) ^ (8 : ℕ))⁻¹ :=
        mul_le_mul_of_nonneg_left hpow (mul_nonneg hc hqpow)
      _ = contourConstant * ((q : ℝ) ^ 6 /
          (scaleConstant * (q : ℝ)) ^ (8 : ℕ)) := by ring
      _ ≤ contourConstant * scaleConstant⁻¹ := mul_le_mul_of_nonneg_left hsave hc
      _ = contourConstant / scaleConstant := by ring
      _ ≤ weightFloor := contourConstant_div_scale_le_weight
  linarith

/-- A positive-coefficient smoothed residue estimate, with no unspecified
analytic input beyond the displayed Dirichlet-series identity and sign. -/
theorem positive_product_value_lower {q m : ℕ} [NeZero q]
    (χ : Fin m → DirichletCharacter ℂ q) (hχ : ∀ i, χ i ≠ 1) (hm : m ≤ 3)
    (f : ℕ → ℂ) (hf : LSeriesSummable f (2 : ℂ))
    (hidentity : ∀ s : ℂ, 1 < s.re → LSeries f s = riemannZeta s * characterProduct χ s)
    (hnonneg : ∀ n, 0 ≤ f n) (hone : f 1 = 1)
    (β : ℝ) (hβlo : 7 / 8 < β) (hβhi : β < 1)
    (hregular : (riemannZeta (β : ℂ) * characterProduct χ (β : ℂ)).re ≤ 0) :
    (weightFloor / 2) * (1 - β) /
        (scaleConstant * (q : ℝ)) ^ (64 * (1 - β)) ≤ ‖characterProduct χ 1‖ := by
  let v : ℝ := scaleConstant * (q : ℝ)
  let x : ℝ := v ^ (64 : ℕ)
  have hq : (1 : ℝ) ≤ q := by
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (NeZero.ne q))
  have hK : 2 ≤ scaleConstant := scaleConstant_ge_two
  have hv : 2 ≤ v := by dsimp [v]; nlinarith
  have hvp : 0 < v := by linarith
  have hx : 2 ≤ x := by
    have hp : v ^ (1 : ℕ) ≤ v ^ (64 : ℕ) := pow_le_pow_right₀ (by linarith : 1 ≤ v) (by norm_num)
    dsimp [x]
    have hp' : v ≤ v ^ (64 : ℕ) := by simpa using hp
    exact hv.trans hp'
  have hα : 0 < 1 - β := by linarith
  have hxpow : 0 < x ^ (1 - β) := Real.rpow_pos_of_pos (by linarith) _
  have hlower := smoothed_residue_lower_bound χ hχ hm f hf hidentity hnonneg hone β x hβlo hβhi hx hregular
  have herr := left_error_le_half_weight q β hβlo
  change contourConstant * (q : ℝ) ^ 6 * x ^ leftLine β / 2 ≤ weightFloor / 2 at herr
  change weightFloor ≤ contourConstant * (q : ℝ) ^ 6 * x ^ leftLine β / 2 +
    x ^ (1 - β) / (1 - β) * ‖characterProduct χ 1‖ at hlower
  have hpos : weightFloor / 2 ≤ x ^ (1 - β) / (1 - β) * ‖characterProduct χ 1‖ := by linarith
  have hxidentity : x ^ (1 - β) = v ^ (64 * (1 - β)) := by
    dsimp [x]
    rw [Real.rpow_mul hvp.le]
    rw [show v ^ (64 : ℝ) = v ^ (64 : ℕ) by simpa only [Nat.cast_ofNat] using Real.rpow_natCast v 64]
  rw [← hxidentity]
  apply (div_le_iff₀ hxpow).2
  have h' := mul_le_mul_of_nonneg_right hpos hα.le
  field_simp at h'
  nlinarith

#print axioms weightFloor_pos
#print axioms contourConstant_div_scale_le_weight
#print axioms scale_power_left_le
#print axioms conductor_saving_le_inv_scale
#print axioms left_error_le_half_weight
#print axioms positive_product_value_lower
end GPY.SiegelPositiveResidue
