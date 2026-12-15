import Submission.Maynard.WheelRatio
import Submission.Maynard.MassCollisionEstimate
import Submission.Maynard.PrimeCollisionEstimate
import Submission.Maynard.PrimeSliceEstimate

/-!
# Growing-wheel relative collision and slice errors

For the explicit slowly growing wheel, both the mass and prime collision
errors are negligible relative to their natural wheel-density and logarithmic
scales.  The off-slice prime-dual error is negligible relative to
`(φ(W)/W)(1+log R)`.  These are unconditional limits for arbitrary bounded
sampled tests and arbitrary level sequences eventually at least one; they do
not evaluate the corresponding diagonals or prove a positive margin.
-/

open Filter Finset Real
open scoped BigOperators Topology

namespace Maynard.RelativeErrors

open Maynard.CoefficientSupport Maynard.IdealDiagonal Maynard.SeparatedForms
open Maynard.PrimeDiagonal Maynard.PrimeSlice Maynard.PrimeSliceEstimate
open Maynard.MassCollisionEstimate Maynard.PrimeCollisionEstimate
open Maynard.CollisionBudget Maynard.GrowingWheel Maynard.WheelRatio
open GPY.DivisorHarmonic GPY.ScaleBounds

/-- The exact ideal mass diagonal for the sampled data. -/
noncomputable def sampledMassDiagonal {k : ℕ} (R W : ℕ)
    (F : (Fin k → ℝ) → ℝ) : ℝ :=
  ∑ u ∈ validVectors k R W, (sampledY R F u) ^ 2 / vectorPhi u

/-- The exact independent-coordinate prime diagonal for the sampled data. -/
noncomputable def sampledPrimeDiagonal {k : ℕ} (R W : ℕ)
    (F : (Fin k → ℝ) → ℝ) (i : Fin k) : ℝ :=
  ∑ u ∈ boxTuples k R,
    (primeDualY (validVectors k R W) (sampledCoefficient R W F) i u) ^ 2 /
      Maynard.PrimeKernel.vectorG u

/-- Dividing an absolute collision bound by a positive wheel-density and
logarithmic scale cancels the latter exactly. -/
theorem normalize_bound {a C L w φ d : ℝ} (m : ℕ)
    (hL : 0 < L) (hw : 0 < w) (hφ : 0 < φ)
    (ha : |a| ≤ C * L ^ m * d) :
    |a| / ((φ / w) ^ m * L ^ m) ≤ C * ((w / φ) ^ m * d) := by
  have hden : 0 ≤ (φ / w) ^ m * L ^ m :=
    mul_nonneg (pow_nonneg (div_nonneg hφ.le hw.le) _) (pow_nonneg hL.le _)
  calc
    _ ≤ (C * L ^ m * d) / ((φ / w) ^ m * L ^ m) := div_le_div_of_nonneg_right ha hden
    _ = _ := by simp only [div_pow]; field_simp

/-- Relative mass collision error tends to zero along the explicit wheel. -/
theorem tendsto_sampled_mass_collision_relative {k : ℕ}
    (R : ℕ → ℕ) (hR : ∀ᶠ X : ℕ in atTop, 1 ≤ R X)
    (F : (Fin k → ℝ) → ℝ) (hF : ∀ x, 0 ≤ F x ∧ F x ≤ 1) :
    Tendsto (fun X : ℕ =>
      |massForm (validVectors k (R X) (wheel X))
          (sampledCoefficient (R X) (wheel X) F) - sampledMassDiagonal (R X) (wheel X) F| /
        ((((wheel X).totient : ℝ) / (wheel X : ℝ)) ^ k * logScale (R X) ^ k))
      atTop (𝓝 0) := by
  have hlim : Tendsto (fun X : ℕ => collisionConstant k *
      (((wheel X : ℝ) / ((wheel X).totient : ℝ)) ^ k *
        Real.sqrt (1 / (wheelDepth X : ℝ)))) atTop (𝓝 0) := by
    simpa using (tendsto_wheel_ratio_pow_mul_sqrt_inv k).const_mul (collisionConstant k)
  apply squeeze_zero' ?_ ?_ hlim
  · filter_upwards [] with X
    exact div_nonneg (abs_nonneg _) (mul_nonneg (pow_nonneg (by positivity) _) (pow_nonneg (by
      have := logScale_ge_one (R X); linarith) _))
  · filter_upwards [hR, tendsto_wheelDepth.eventually_ge_atTop 1] with X hRX hD
    have hW : ContainsSmallPrimes (wheel X) (wheelDepth X) :=
      primorial_contains_small_primes (wheelDepth X)
    have hbound := abs_sampled_massForm_sub_diagonal_le hRX hD F hF hW
    have hw : (0 : ℝ) < wheel X := by exact_mod_cast (wheel_properties X).1
    have hφ : (0 : ℝ) < (wheel X).totient := by
      exact_mod_cast (Nat.totient_pos.mpr (wheel_properties X).1)
    have hL : 0 < logScale (R X) := by have := logScale_ge_one (R X); linarith
    exact normalize_bound k hL hw hφ hbound

/-- Relative prime collision error tends to zero on the natural
`(φ(W)/W)^(k+1) (1+log R)^(k+1)` scale. -/
theorem tendsto_sampled_prime_collision_relative {k : ℕ}
    (R : ℕ → ℕ) (hR : ∀ᶠ X : ℕ in atTop, 1 ≤ R X)
    (F : (Fin k → ℝ) → ℝ) (hF : ∀ x, 0 ≤ F x ∧ F x ≤ 1) (i : Fin k) :
    Tendsto (fun X : ℕ =>
      |primeForm (validVectors k (R X) (wheel X))
          (sampledCoefficient (R X) (wheel X) F) i - sampledPrimeDiagonal (R X) (wheel X) F i| /
        ((((wheel X).totient : ℝ) / (wheel X : ℝ)) ^ (k + 1) * logScale (R X) ^ (k + 1)))
      atTop (𝓝 0) := by
  have hlim : Tendsto (fun X : ℕ => primeCollisionConstant k *
      (((wheel X : ℝ) / ((wheel X).totient : ℝ)) ^ (k + 1) *
        Real.sqrt (1 / (wheelDepth X : ℝ)))) atTop (𝓝 0) := by
    simpa using (tendsto_wheel_ratio_pow_mul_sqrt_inv (k + 1)).const_mul (primeCollisionConstant k)
  apply squeeze_zero' ?_ ?_ hlim
  · filter_upwards [] with X
    exact div_nonneg (abs_nonneg _) (mul_nonneg (pow_nonneg (by positivity) _) (pow_nonneg (by
      have := logScale_ge_one (R X); linarith) _))
  · filter_upwards [hR, tendsto_wheelDepth.eventually_ge_atTop 1] with X hRX hD
    have hW : ContainsSmallPrimes (wheel X) (wheelDepth X) :=
      primorial_contains_small_primes (wheelDepth X)
    have hbound := abs_sampled_primeForm_sub_yDiagonal_le hRX hD F hF hW i
    have hw : (0 : ℝ) < wheel X := by exact_mod_cast (wheel_properties X).1
    have hφ : (0 : ℝ) < (wheel X).totient := by
      exact_mod_cast (Nat.totient_pos.mpr (wheel_properties X).1)
    have hL : 0 < logScale (R X) := by have := logScale_ge_one (R X); linarith
    exact normalize_bound (k + 1) hL hw hφ hbound

/-- Uniform relative off-slice error, for any moving valid dual vector with
selected coordinate one. -/
theorem tendsto_sampled_offSlice_relative {k : ℕ}
    (R : ℕ → ℕ) (F : (Fin k → ℝ) → ℝ) (hF : ∀ x, 0 ≤ F x ∧ F x ≤ 1)
    (i : Fin k) (u : ℕ → Fin k → ℕ)
    (hu : ∀ᶠ X : ℕ in atTop,
      u X ∈ validVectors k (R X) (wheel X) ∧ u X i = 1) :
    Tendsto (fun X : ℕ =>
      |offSliceRemainder (validVectors k (R X) (wheel X)) (sampledY (R X) F) i (u X)| /
        ((((wheel X).totient : ℝ) / (wheel X : ℝ)) * logScale (R X)))
      atTop (𝓝 0) := by
  have hlim : Tendsto (fun X : ℕ => offSliceConstant k *
      (((wheel X : ℝ) / ((wheel X).totient : ℝ)) *
        Real.sqrt (1 / (wheelDepth X : ℝ)))) atTop (𝓝 0) := by
    simpa only [pow_one, mul_zero] using
      (tendsto_wheel_ratio_pow_mul_sqrt_inv 1).const_mul (offSliceConstant k)
  apply squeeze_zero' ?_ ?_ hlim
  · filter_upwards [] with X
    exact div_nonneg (abs_nonneg _) (mul_nonneg (by positivity) (by
      have := logScale_ge_one (R X); linarith))
  · filter_upwards [hu, tendsto_wheelDepth.eventually_ge_atTop 1] with X huX hD
    have hW : ContainsSmallPrimes (wheel X) (wheelDepth X) :=
      primorial_contains_small_primes (wheelDepth X)
    have hbound := abs_offSliceRemainder_le hD (validVectors k (R X) (wheel X))
      (sampledY (R X) F) (fun _ h => h)
      (fun r hr => sampledY_abs_le_one F hF r) hW i huX.1 huX.2
    have hw : (0 : ℝ) < wheel X := by exact_mod_cast (wheel_properties X).1
    have hφ : (0 : ℝ) < (wheel X).totient := by
      exact_mod_cast (Nat.totient_pos.mpr (wheel_properties X).1)
    have hL : 0 < logScale (R X) := by have := logScale_ge_one (R X); linarith
    simpa only [pow_one] using normalize_bound 1 hL hw hφ (by simpa only [pow_one] using hbound)

#print axioms normalize_bound
#print axioms tendsto_sampled_mass_collision_relative
#print axioms tendsto_sampled_prime_collision_relative
#print axioms tendsto_sampled_offSlice_relative

end Maynard.RelativeErrors
