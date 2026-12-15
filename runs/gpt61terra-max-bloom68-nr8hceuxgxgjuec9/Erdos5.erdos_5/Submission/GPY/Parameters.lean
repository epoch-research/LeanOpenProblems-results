import Mathlib

/-!
# The critical GPY coefficient

GPY's averaged first moment has leading coefficient
`eta + coefficient k ell * (log R / log N) - 1`. The coefficient tends to
4 as `ell → ∞`, `k = ell²`. At level of distribution 1/2, where
`log R / log N` must be strictly below 1/4, this leaves an arbitrarily
small positive deficit; the `eta` term supplied by averaging over the
*other* shifts is what overcomes it. All assertions in this file are
purely algebraic. No prime distribution estimates are assumed or proved.
-/

namespace GPY.Parameters

/-- The exact coefficient in GPY, *Primes in Tuples I*, (3.8). -/
noncomputable def coefficient (k ell : ℕ) : ℝ :=
  (2 * (k : ℝ) / ((k : ℝ) + 2 * (ell : ℝ) + 1)) *
    ((2 * (ell : ℝ) + 1) / ((ell : ℝ) + 1))

/-- For every finite choice of parameters, the GPY coefficient is below 4. -/
theorem coefficient_nonneg_lt_four (k ell : ℕ) :
    0 ≤ coefficient k ell ∧ coefficient k ell < 4 := by
  let a : ℝ := 2 * (k : ℝ) / ((k : ℝ) + 2 * (ell : ℝ) + 1)
  let b : ℝ := (2 * (ell : ℝ) + 1) / ((ell : ℝ) + 1)
  have hd₁ : 0 < (k : ℝ) + 2 * (ell : ℝ) + 1 := by positivity
  have hd₂ : 0 < (ell : ℝ) + 1 := by positivity
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have ha₂ : a < 2 := by
    dsimp [a]
    apply (div_lt_iff₀ hd₁).2
    nlinarith [show (0 : ℝ) ≤ (ell : ℝ) by positivity]
  have hb₂ : b < 2 := by
    dsimp [b]
    apply (div_lt_iff₀ hd₂).2
    nlinarith
  have hprod : a * b ≤ a * 2 := mul_le_mul_of_nonneg_left hb₂.le ha
  have hfinal : a * b < 4 := by nlinarith
  exact ⟨mul_nonneg ha hb, hfinal⟩

noncomputable def criticalFactor (x : ℝ) : ℝ :=
  (2 * x ^ 2 / (x ^ 2 + 2 * x + 1)) * ((2 * x + 1) / (x + 1))

/-- An exact expression for the deficit when `k = ell²`. -/
theorem exact_deficit (x : ℝ) (hx : 0 < x) :
    4 - criticalFactor x = (10 * x ^ 2 + 12 * x + 4) / (x + 1) ^ 3 := by
  have h₁ : x ^ 2 + 2 * x + 1 ≠ 0 := by nlinarith [sq_nonneg x]
  have h₂ : x + 1 ≠ 0 := by linarith
  dsimp [criticalFactor]
  field_simp
  <;> ring

/-- Quantitative convergence to 4, with no limiting argument. -/
theorem criticalFactor_gt_four_sub (x : ℝ) (hx : 0 < x) :
    4 - 10 / x < criticalFactor x := by
  have hx1 : 0 < x + 1 := by linarith
  have hp : 0 < (x + 1) ^ 3 := pow_pos hx1 _
  have hpoly : x * (10 * x ^ 2 + 12 * x + 4) < 10 * (x + 1) ^ 3 := by
    nlinarith [sq_nonneg x]
  have hr : (10 * x ^ 2 + 12 * x + 4) / (x + 1) ^ 3 < 10 / x := by
    apply (div_lt_div_iff₀ hp hx).2
    nlinarith
  have he := exact_deficit x hx
  linarith

/-- The real parametrisation agrees exactly with the natural GPY parameters. -/
theorem coefficient_square (ell : ℕ) :
    coefficient (ell ^ 2) ell = criticalFactor ell := by
  simp [coefficient, criticalFactor]

/-- For every requested logarithmic length, choose fixed GPY parameters and a
strictly subcritical sieve exponent for which the averaged leading coefficient
is positive. This is the numerical point that yields *zero*, not merely an
unspecified finite limit, once the separate GPY moment estimate is supplied. -/
theorem choose_parameters (eta : ℝ) (heta : 0 < eta) :
    ∃ k ell : ℕ, ∃ δ : ℝ,
      0 < k ∧ 0 < ell ∧ 0 < δ ∧ δ < 1 / 4 ∧
      0 < eta + coefficient k ell * (1 / 4 - δ) - 1 := by
  obtain ⟨ell, hell⟩ := exists_nat_gt (20 / eta)
  have h20 : 0 < 20 / eta := by positivity
  have hellposR : (0 : ℝ) < ell := h20.trans hell
  have hellpos : 0 < ell := by exact_mod_cast hellposR
  let δ : ℝ := min (eta / 16) (1 / 8)
  have hδpos : 0 < δ := by dsimp [δ]; positivity
  have hδeta : δ ≤ eta / 16 := min_le_left _ _
  have hδsmall : δ ≤ 1 / 8 := min_le_right _ _
  have hδquarter : δ < 1 / 4 := by linarith
  have hell_eta : (20 : ℝ) < eta * ell := by
    simpa [mul_comm] using (div_lt_iff₀ heta).mp hell
  have hten : 10 / (ell : ℝ) < eta / 2 := by
    apply (div_lt_iff₀ hellposR).2
    nlinarith
  have hc := criticalFactor_gt_four_sub (ell : ℝ) hellposR
  rw [← coefficient_square] at hc
  have hcoef := coefficient_nonneg_lt_four (ell ^ 2) ell
  have hmul : coefficient (ell ^ 2) ell * δ ≤ 4 * δ :=
    mul_le_mul_of_nonneg_right hcoef.2.le hδpos.le
  refine ⟨ell ^ 2, ell, δ, pow_pos hellpos _, hellpos, hδpos, hδquarter, ?_⟩
  nlinarith

#print axioms coefficient_nonneg_lt_four
#print axioms exact_deficit
#print axioms criticalFactor_gt_four_sub
#print axioms coefficient_square
#print axioms choose_parameters

end GPY.Parameters
