import Submission.Maynard.QuantitativeWeight
import Submission.Maynard.PresieveMassLimit

/-!
# Quantitative size of the sampled weights and mass scale

The actual bounded-profile multidimensional Selberg weight has a uniform
second moment at most a fixed logarithmic power times the ambient scale.
The natural pre-sieved mass scale is at least the ambient scale divided by a
fixed logarithmic power.  Both inequalities are deliberately coarse but
suffice for quantitative unweighted consequences of positive sieve mass.
-/

open Finset Filter Real
open scoped BigOperators Topology

namespace Maynard.SampledWeightMoment

open Maynard.MultiSieve Maynard.CoefficientSupport Maynard.SampledRemainders
open Maynard.QuantitativeWeight Maynard.PresieveMassLimit
open GPY.ScaleBounds GPY.Bridge

/-- A uniform second-moment upper bound for the sampled Selberg square
weights.  The displayed exponent depends only on the fixed dimension. -/
theorem sampledWeight_second_moment {k X R W : ℕ} (hk : 0 < k) (hX : 1 ≤ X)
    (hRX : R ≤ X) (F : (Fin k → ℝ) → ℝ)
    (hF : ∀ x, 0 ≤ F x ∧ F x ≤ 1)
    (h : Fin k → ℕ) (hshift : ∀ i, h i ≤ X) :
    (∑ n ∈ Finset.Ioc X (2 * X),
      sieveWeight (validVectors k R W) (sampledCoefficient R W F) h n ^ 2) ≤
        (3 * (k : ℝ) * (X : ℝ)) *
          logScale (3 * X) ^ (20 * k + 2 ^ (4 * k)) := by
  let L := logScale X
  let M := logScale (3 * X)
  let b : ℕ := 2 ^ (4 * k)
  have hL : 0 ≤ L := by dsimp [L]; have := logScale_ge_one X; linarith
  have hLM : L ≤ M := by
    apply logScale_mono_nat
    omega
  have hM : 0 ≤ M := hL.trans hLM
  have hcoeff : ∀ d ∈ validVectors k R W,
      |sampledCoefficient R W F d| ≤ L ^ (5 * k) := by
    intro d hd
    exact sampledCoefficient_abs_le_ambient hRX F hF hd
  have hsq : ∀ d ∈ validVectors k R W, Squarefree (∏ i, d i) := by
    intro d hd
    exact (mem_validVectors_iff.mp hd).2.2.1
  have hm := sum_sieveWeight_sq_le hk hX (validVectors k R W)
    (sampledCoefficient R W F) h hshift (L ^ (5 * k)) (pow_nonneg hL _) hsq hcoeff
  have hpower : (L ^ (5 * k)) ^ 4 ≤ M ^ (20 * k) := by
    calc
      _ ≤ (M ^ (5 * k)) ^ 4 :=
        pow_le_pow_left₀ (pow_nonneg hL _) (pow_le_pow_left₀ hL hLM _) _
      _ = _ := by rw [← pow_mul]; congr 1; omega
  have hscale : 0 ≤ (k : ℝ) * (((3 * X : ℕ) : ℝ) * M ^ b) := by positivity
  calc
    _ ≤ (L ^ (5 * k)) ^ 4 * ((k : ℝ) * (((3 * X : ℕ) : ℝ) * M ^ b)) := hm
    _ ≤ M ^ (20 * k) * ((k : ℝ) * (((3 * X : ℕ) : ℝ) * M ^ b)) :=
      mul_le_mul_of_nonneg_right hpower hscale
    _ = _ := by
      change M ^ (20 * k) * ((k : ℝ) * (((3 * X : ℕ) : ℝ) * M ^ b)) =
        (3 * (k : ℝ) * (X : ℝ)) * M ^ (20 * k + b)
      rw [pow_add]
      push_cast
      ring

/-- A uniform logarithmic lower bound for the growing-wheel mass scale. -/
theorem massScale_ge_div_log (δ : ℝ) (k X : ℕ) (hX : 0 < X) :
    (X : ℝ) / logScale X ^ (k + 1) ≤ massScale δ k X := by
  let L := logScale X
  let S := massScale δ k X
  have hL : 0 < L := by dsimp [L]; have := logScale_ge_one X; linarith
  have hS : 0 < S := massScale_pos hX
  have h := mass_remainder_div_scale_le (δ := δ) (k := k) hX
  change ((X : ℝ) / L ^ (k + 2)) / S ≤ 1 / L at h
  have h' := (div_le_iff₀ hS).mp h
  have h'' := (div_le_iff₀ (pow_pos hL (k + 2))).mp h'
  apply (div_le_iff₀ (pow_pos hL (k + 1))).2
  have hp : L ^ (k + 2) = L ^ (k + 1) * L := by
    rw [show k + 2 = (k + 1) + 1 by omega, pow_succ]
  rw [hp] at h''
  have heq : (1 / L * S) * (L ^ (k + 1) * L) = S * L ^ (k + 1) := by
    field_simp
  rwa [heq] at h''

#print axioms sampledWeight_second_moment
#print axioms massScale_ge_div_log

end Maynard.SampledWeightMoment
