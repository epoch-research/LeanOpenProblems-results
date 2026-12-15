import Submission.GPY.SmoothPolynomial

/-!
# Finite high-smoothing coefficients with a positive GPY model

The beta forms of finite normalized monomial combinations are exactly the
mixed binomial/factorial constants already evaluated in the mixed local
Mellin analysis.  Consequently, for every positive window parameter there
is a *finite* combination of degrees above the explicit high-smoothing
threshold with a positive critical GPY model.  Transferring these constants
to actual prime moments is separate.
-/

open Complex Real Finset Filter Set MeasureTheory intervalIntegral Polynomial
open scoped Topology BigOperators
set_option maxHeartbeats 8000000
namespace GPY.SmoothModelConstants
open GPY.SmoothApproximation GPY.SmoothCritical GPY.SmoothPolynomial
open GPY.MixedHighSmoothLocal GPY.HighSmoothTail GPY.BetaConstants

/-- One beta cross term is the exact mixed GPY constant. -/
theorem beta_cross_integral (d u v : ℕ) (hd : 0 < d) :
    (∫ y : ℝ in Set.Icc 0 1,
      betaWeight (d - 1) y * normalizedPower u y * normalizedPower v y) =
      mixedConstant d u v := by
  let φ : ℝ → ℝ := fun x => x ^ (d - 1) * (1 - x) ^ (u + v) /
    (((d - 1).factorial : ℝ) * (u.factorial : ℝ) * (v.factorial : ℝ))
  rw [integral_unitInterval]
  calc
    _ = ∫ y : ℝ in (0 : ℝ)..1, φ (1 - y) := by
      apply intervalIntegral.integral_congr
      intro y hy
      dsimp [φ, betaWeight, normalizedPower]
      rw [show (1 : ℝ) - (1 - y) = y by ring, pow_add]
      ring
    _ = ∫ x : ℝ in (0 : ℝ)..1, φ x := by
      simpa only [sub_self, sub_zero] using
        (intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := (1 : ℝ)) φ 1)
    _ = mixedConstant d u v := by
      simpa only [φ, mixedConstant, one_pow, mul_one] using
        beta_gpy_constant d u v hd 1 (by norm_num)

/-- Squaring a finite sum of normalized monomials and integrating its beta
model gives exactly the finite quadratic form in the mixed constants. -/
theorem beta_sum_square (d : ℕ) (hd : 0 < d) (I : Finset ℕ)
    (degree : ℕ → ℕ) (c : ℕ → ℝ) :
    (∫ y : ℝ in Set.Icc 0 1,
      betaWeight (d - 1) y * (∑ i ∈ I, c i * normalizedPower (degree i) y) ^ 2) =
      ∑ i ∈ I, ∑ j ∈ I, c i * c j * mixedConstant d (degree i) (degree j) := by
  classical
  let F : ℕ → ℕ → ℝ → ℝ := fun i j y =>
    (c i * c j) * (betaWeight (d - 1) y * normalizedPower (degree i) y * normalizedPower (degree j) y)
  have hc (i j : ℕ) : Continuous (F i j) := by
    dsimp [F, betaWeight, normalizedPower]
    fun_prop
  have hi (i j : ℕ) : IntegrableOn (F i j) (Set.Icc 0 1) := (hc i j).integrableOn_Icc
  have hsum (y : ℝ) : betaWeight (d - 1) y *
      (∑ i ∈ I, c i * normalizedPower (degree i) y) ^ 2 =
      ∑ i ∈ I, ∑ j ∈ I, F i j y := by
    rw [pow_two, Finset.sum_mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi'
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj'
    dsimp [F]
    ring
  simp_rw [hsum]
  rw [MeasureTheory.integral_finsetSum I]
  · apply Finset.sum_congr rfl
    intro i hi'
    rw [MeasureTheory.integral_finsetSum I]
    · apply Finset.sum_congr rfl
      intro j hj'
      dsimp [F]
      rw [MeasureTheory.integral_const_mul, beta_cross_integral d (degree i) (degree j) hd]
    · intro j hj'
      exact hi i j
  · intro i hi'
    apply integrable_finsetSum
    intro j hj'
    exact hi i j

/-- The finite mixed mass constant for the smoothed polynomial. -/
noncomputable def smoothMassConstant (k ell q N : ℕ) : ℝ :=
  ∑ i ∈ (smoothRemainder ell q N).support,
    ∑ j ∈ (smoothRemainder ell q N).support,
      smoothCoefficient ell q N i * smoothCoefficient ell q N j *
        mixedConstant k (smoothDegree ell q i) (smoothDegree ell q j)

/-- The finite mixed inside-shift constant for the smoothed polynomial. -/
noncomputable def smoothInsideConstant (k ell q N : ℕ) : ℝ :=
  ∑ i ∈ (smoothRemainder ell q N).support,
    ∑ j ∈ (smoothRemainder ell q N).support,
      smoothCoefficient ell q N i * smoothCoefficient ell q N j *
        mixedConstant (k - 1) (smoothDegree ell q i + 1) (smoothDegree ell q j + 1)

/-- The smooth mass model is exactly its finite mixed constant. -/
theorem smoothMassConstant_eq_model (k ell q N : ℕ) (hk : 0 < k) :
    massModel k (smoothDerivative ell q N) = smoothMassConstant k ell q N := by
  unfold massModel smoothMassConstant
  simp_rw [smoothDerivative_eq_sum]
  exact beta_sum_square k hk (smoothRemainder ell q N).support
    (smoothDegree ell q) (smoothCoefficient ell q N)

/-- The smooth inside model is exactly the finite mixed inside constant. -/
theorem smoothInsideConstant_eq_model (k ell q N : ℕ) (hk : 2 ≤ k) :
    insideModel k (smoothPrimitive ell q N) = smoothInsideConstant k ell q N := by
  unfold insideModel smoothInsideConstant
  simp_rw [smoothPrimitive_eq_sum]
  have heq : (fun j : ℕ => normalizedPrimitivePower (smoothDegree ell q j)) =
      (fun j : ℕ => normalizedPower (smoothDegree ell q j + 1)) := rfl
  simp_rw [show ∀ j y, normalizedPrimitivePower (smoothDegree ell q j) y =
      normalizedPower (smoothDegree ell q j + 1) y from fun _ _ => rfl]
  have h := beta_sum_square (k - 1) (by omega : 0 < k - 1)
    (smoothRemainder ell q N).support (fun j => smoothDegree ell q j + 1)
    (smoothCoefficient ell q N)
  simpa only [show k - 1 - 1 = k - 2 by omega] using h

/-- Arbitrarily short logarithmic windows admit a finite combination of
high-smoothing degrees whose actual mixed local constants have strictly
positive GPY leading coefficient. -/
theorem exists_positive_high_smooth_constants (eta : ℝ) (heta : 0 < eta) :
    ∃ k ell N : ℕ, ∃ δ : ℝ,
      2 ≤ k ∧ 0 < ell ∧ 0 < δ ∧ δ < 1 / 4 ∧
      0 < smoothMassConstant k ell (smoothThreshold k) N ∧
      0 < eta * smoothMassConstant k ell (smoothThreshold k) N +
        (1 / 4 - δ) * (k : ℝ) * smoothInsideConstant k ell (smoothThreshold k) N -
        smoothMassConstant k ell (smoothThreshold k) N := by
  obtain ⟨k, ell, δ, hk, hell, hδ, hδq, hmodel⟩ := exists_high_vanishing_positive_model eta heta
  obtain ⟨N, hmass, hlead⟩ := hmodel (smoothThreshold k)
  rw [smoothMassConstant_eq_model k ell (smoothThreshold k) N (by omega)] at hmass hlead
  rw [smoothInsideConstant_eq_model k ell (smoothThreshold k) N hk] at hlead
  exact ⟨k, ell, N, δ, hk, hell, hδ, hδq, hmass, hlead⟩

#print axioms beta_cross_integral
#print axioms beta_sum_square
#print axioms smoothMassConstant_eq_model
#print axioms smoothInsideConstant_eq_model
#print axioms exists_positive_high_smooth_constants
end GPY.SmoothModelConstants
