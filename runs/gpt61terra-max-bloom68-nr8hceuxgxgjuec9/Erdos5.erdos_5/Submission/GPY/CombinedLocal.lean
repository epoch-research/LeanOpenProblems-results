import Submission.GPY.MixedCombination

/-!
# Uniform local asymptotics for finite high-smoothing combinations

For any fixed finite linear combination of GPY weights whose residual
monomial degrees exceed the explicit threshold, both the mass and the
prime-conditioned local lcm forms have the exact mixed GPY constants,
uniformly over logarithmic tuple windows.  No prime-distribution hypothesis
is used here.
-/

open Complex Real Finset Filter Set MeasureTheory
open scoped Topology BigOperators ArithmeticFunction
set_option maxHeartbeats 8000000
namespace GPY.CombinedLocal
open GPY.MixedFiniteIntegral GPY.MixedHighSmoothLocal GPY.MixedCombination
open GPY.HighSmoothTail GPY.GenericDiagonal GPY.SelbergBridge GPY.RootDensity
open GPY.TupleShiftSets GPY.SingularConvergence GPY.ScaledEulerPointwise

/-- Finite absolute coefficient sum used to transfer a uniform mixed error. -/
noncomputable def coefficientSize (I : Finset ℕ) (c : ℕ → ℝ) : ℝ :=
  ∑ i ∈ I, ∑ j ∈ I, |c i * c j|

theorem coefficientSize_nonneg (I : Finset ℕ) (c : ℕ → ℝ) : 0 ≤ coefficientSize I c := by
  unfold coefficientSize
  exact Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _))

/-- A uniform error for every mixed term controls the finite combination. -/
theorem weighted_mixed_error_le (I : Finset ℕ) (c : ℕ → ℝ) (f g : ℕ → ℕ → ℝ)
    (η : ℝ) (hη : 0 ≤ η) (h : ∀ i ∈ I, ∀ j ∈ I, |f i j - g i j| ≤ η) :
    |(∑ i ∈ I, ∑ j ∈ I, c i * c j * f i j) -
      (∑ i ∈ I, ∑ j ∈ I, c i * c j * g i j)| ≤ coefficientSize I c * η := by
  classical
  have heq : (∑ i ∈ I, ∑ j ∈ I, c i * c j * f i j) -
      (∑ i ∈ I, ∑ j ∈ I, c i * c j * g i j) =
        ∑ i ∈ I, ∑ j ∈ I, (c i * c j) * (f i j - g i j) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  rw [heq]
  calc
    _ ≤ ∑ i ∈ I, |∑ j ∈ I, (c i * c j) * (f i j - g i j)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ I, ∑ j ∈ I, |(c i * c j) * (f i j - g i j)| := by
      apply Finset.sum_le_sum
      intro i hi
      exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ I, ∑ j ∈ I, |c i * c j| * η := by
      apply Finset.sum_le_sum
      intro i hi
      apply Finset.sum_le_sum
      intro j hj
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (h i hi j hj) (abs_nonneg _)
    _ = coefficientSize I c * η := by
      unfold coefficientSize
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.sum_mul]

/-- The finite mixed constant for pole degree `d ≤ k`. -/
noncomputable def combinedConstant (k d : ℕ) (I : Finset ℕ)
    (degree : ℕ → ℕ) (c : ℕ → ℝ) : ℝ :=
  ∑ i ∈ I, ∑ j ∈ I, c i * c j *
    mixedConstant d (k + degree i - d) (k + degree j - d)

/-- The common mass normalization of a combined local form. -/
noncomputable def combinedPoint (R k d : ℕ) (S : Finset ℕ) (ν : ArithmeticFunction ℝ)
    (I : Finset ℕ) (degree : ℕ → ℕ) (c : ℕ → ℝ) : ℝ :=
  localQuadratic (primorial R) ν (paddedWeight R (combinedCoefficient R S I degree c)) /
    Real.log (R : ℝ) ^ (2 * k - d)

theorem combinedPoint_eq_mixed (R k d : ℕ) (S : Finset ℕ) (hR : 2 ≤ R) (hd : d ≤ k)
    (ν : ArithmeticFunction ℝ) (I : Finset ℕ) (degree : ℕ → ℕ) (c : ℕ → ℝ) :
    combinedPoint R k d S ν I degree c =
      ∑ i ∈ I, ∑ j ∈ I, c i * c j * mixedPoint R k (degree i) (degree j) d S ν :=
  combined_localQuadratic_normalized R k d S hR hd ν I degree c

/-- The ideal finite sum factors out a common singular-series value. -/
theorem combined_ideal_sum (k d : ℕ) (I : Finset ℕ) (degree : ℕ → ℕ) (c : ℕ → ℝ) (σ : ℝ) :
    (∑ i ∈ I, ∑ j ∈ I, c i * c j *
      (mixedConstant d (k + degree i - d) (k + degree j - d) * σ)) =
        combinedConstant k d I degree c * σ := by
  unfold combinedConstant
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j hj
  ring

/-- Uniform logarithmic-window mass evaluation for every fixed finite
high-smoothing combination. -/
theorem combined_mass_evaluation (k : ℕ) (I : Finset ℕ) (degree : ℕ → ℕ) (c : ℕ → ℝ)
    (hdegree : ∀ i ∈ I, smoothThreshold k ≤ degree i)
    (A : ℝ) (hA : 0 ≤ A) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ R : ℕ in atTop, ∀ H : ℕ, (H : ℝ) ≤ A * Real.log (R : ℝ) →
      ∀ S ∈ tupleWindow H k,
        |combinedPoint R k k S (massDensity S) I degree c -
          combinedConstant k k I degree c * singularSeries S| ≤ ε := by
  let W : ℝ := coefficientSize I c
  let η : ℝ := ε / (W + 1)
  have hW : 0 ≤ W := coefficientSize_nonneg I c
  have hη : 0 < η := by dsimp [η]; positivity
  have hWη : W * η ≤ ε := by
    dsimp [η]
    have hd : 0 < W + 1 := by linarith
    calc
      W * (ε / (W + 1)) = (W * ε) / (W + 1) := by ring
      _ ≤ ε := (div_le_iff₀ hd).2 (by nlinarith)
  have hpairs : ∀ᶠ R : ℕ in atTop, ∀ i ∈ I, ∀ j ∈ I,
      ∀ H : ℕ, (H : ℝ) ≤ A * Real.log (R : ℝ) → ∀ S ∈ tupleWindow H k,
        |mixedPoint R k (degree i) (degree j) k S (massDensity S) -
          mixedConstant k (degree i) (degree j) * singularSeries S| ≤ η := by
    apply (Filter.eventually_all_finset I).2
    intro i hi
    apply (Filter.eventually_all_finset I).2
    intro j hj
    exact mixed_mass_evaluation_high_smoothing k (degree i) (degree j)
      (hdegree i hi) (hdegree j hj) A hA η hη
  filter_upwards [eventually_ge_atTop 2, hpairs] with R hR hp H hH S hS
  rw [combinedPoint_eq_mixed R k k S hR (le_refl k)]
  rw [← combined_ideal_sum k k I degree c (singularSeries S)]
  apply (weighted_mixed_error_le I c _ _ η hη.le ?_).trans hWη
  intro i hi j hj
  simpa only [Nat.add_sub_cancel_left] using hp i hi j hj H hH S hS

/-- Uniform logarithmic-window prime-conditioned evaluation, with the exact
effective degree and augmented singular series. -/
theorem combined_prime_evaluation (k : ℕ) (I : Finset ℕ) (degree : ℕ → ℕ) (c : ℕ → ℝ)
    (hdegree : ∀ i ∈ I, smoothThreshold k ≤ degree i)
    (A : ℝ) (hA : 0 ≤ A) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ R : ℕ in atTop, ∀ H : ℕ, (H : ℝ) ≤ A * Real.log (R : ℝ) →
      ∀ S ∈ tupleWindow H k, ∀ h ≤ H,
        |combinedPoint R k (GPY.PrimeEulerAnalytic.degree S h) S (primeDensity S h) I degree c -
          combinedConstant k (GPY.PrimeEulerAnalytic.degree S h) I degree c *
            singularSeries (insert h S)| ≤ ε := by
  let W : ℝ := coefficientSize I c
  let η : ℝ := ε / (W + 1)
  have hW : 0 ≤ W := coefficientSize_nonneg I c
  have hη : 0 < η := by dsimp [η]; positivity
  have hWη : W * η ≤ ε := by
    dsimp [η]
    have hd : 0 < W + 1 := by linarith
    calc
      W * (ε / (W + 1)) = (W * ε) / (W + 1) := by ring
      _ ≤ ε := (div_le_iff₀ hd).2 (by nlinarith)
  have hpairs : ∀ᶠ R : ℕ in atTop, ∀ i ∈ I, ∀ j ∈ I,
      ∀ H : ℕ, (H : ℝ) ≤ A * Real.log (R : ℝ) → ∀ S ∈ tupleWindow H k, ∀ h ≤ H,
        |mixedPoint R k (degree i) (degree j) (GPY.PrimeEulerAnalytic.degree S h) S
            (primeDensity S h) -
          mixedConstant (GPY.PrimeEulerAnalytic.degree S h)
            (k + degree i - GPY.PrimeEulerAnalytic.degree S h)
            (k + degree j - GPY.PrimeEulerAnalytic.degree S h) * singularSeries (insert h S)| ≤ η := by
    apply (Filter.eventually_all_finset I).2
    intro i hi
    apply (Filter.eventually_all_finset I).2
    intro j hj
    exact mixed_prime_evaluation_high_smoothing k (degree i) (degree j)
      (hdegree i hi) (hdegree j hj) A hA η hη
  filter_upwards [eventually_ge_atTop 2, hpairs] with R hR hp H hH S hS h hh
  have hcard : S.card = k := (Finset.mem_powersetCard.mp hS).2
  let d := GPY.PrimeEulerAnalytic.degree S h
  have hd : d ≤ k := by simpa only [d, hcard] using GPY.UniformEulerFactors.prime_degree_le_card S h
  rw [combinedPoint_eq_mixed R k d S hR hd]
  rw [← combined_ideal_sum k d I degree c (singularSeries (insert h S))]
  apply (weighted_mixed_error_le I c _ _ η hη.le ?_).trans hWη
  intro i hi j hj
  exact hp i hi j hj H hH S hS h hh

#print axioms coefficientSize_nonneg
#print axioms weighted_mixed_error_le
#print axioms combinedPoint_eq_mixed
#print axioms combined_ideal_sum
#print axioms combined_mass_evaluation
#print axioms combined_prime_evaluation
end GPY.CombinedLocal
