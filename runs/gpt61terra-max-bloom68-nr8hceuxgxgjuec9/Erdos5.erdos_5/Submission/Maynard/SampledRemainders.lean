import Submission.Maynard.CoefficientBounds

/-!
# Unconditional remainders for the actual sampled Maynard weights

The explicit inverse-form coefficients have positive, squarefree,
product-cutoff support, are coprime to the pre-sieve modulus, and are
bounded by a fixed logarithmic power.  Therefore the previously proved
pre-sieved mass and Bombieri–Vinogradov remainder estimates apply directly
to these coefficients, including a growing squarefree polylogarithmic
pre-sieve.  This module does not evaluate the remaining local main terms.
-/

open Filter Finset Real
open scoped Topology BigOperators

namespace Maynard.SampledRemainders

open Maynard.CoefficientSupport Maynard.CoefficientBounds Maynard.Presieve
open Maynard.PresieveBV GPY.ScaleBounds GPY.Bridge

/-- The logarithmic scale is monotone on natural numbers, including zero. -/
theorem logScale_mono_nat {R X : ℕ} (h : R ≤ X) : logScale R ≤ logScale X := by
  by_cases hR : R = 0
  · subst R
    simpa [logScale] using logScale_ge_one X
  · have hRp : (0 : ℝ) < R := by exact_mod_cast Nat.pos_of_ne_zero hR
    have hle : (R : ℝ) ≤ X := by exact_mod_cast h
    have hlog := Real.log_le_log hRp hle
    dsimp [logScale]
    linarith

/-- At the fixed-power sieve level, the product cutoff is no larger than the
ambient scale. -/
theorem level_le_scale {δ : ℝ} (hδ : 0 ≤ δ) {X : ℕ} (hX : 1 ≤ X) :
    level δ X ≤ X :=
  (Nat.le_self_pow (by norm_num : 2 ≠ 0) (level δ X)).trans
    (level_sq_le_X δ hδ X hX)

/-- The sampled coefficient bound in terms of the ambient logarithmic
scale, rather than the smaller product cutoff. -/
theorem sampledCoefficient_abs_le_ambient {k R W X : ℕ}
    (hRX : R ≤ X) (F : (Fin k → ℝ) → ℝ)
    (hF : ∀ x, 0 ≤ F x ∧ F x ≤ 1)
    {d : Fin k → ℕ} (hd : d ∈ validVectors k R W) :
    |sampledCoefficient R W F d| ≤ logScale X ^ (5 * k) := by
  have hL : 0 ≤ logScale R := by have := logScale_ge_one R; linarith
  exact (sampledCoefficient_abs_le_log F hF hd).trans
    (pow_le_pow_left₀ hL (logScale_mono_nat hRX) _)

/-- Unconditional fixed-power BV remainder for the sampled multidimensional
prime-log moment, uniformly over all admissible pre-sieve moduli and shifts.
The local prime main term on the right is exact but not evaluated here. -/
theorem eventually_sampled_preTheta_error_le
    (δ : ℝ) (hδ : 0 < δ) (hδq : δ < 1 / 4)
    (k t w : ℕ) (F : (Fin k → ℝ) → ℝ)
    (hF : ∀ x, 0 ≤ F x ∧ F x ≤ 1) :
    ∀ᶠ X : ℕ in atTop, ∀ (W v : ℕ) (h : Fin k → ℕ) (i : Fin k),
      0 < W → Squarefree W → (W : ℝ) ≤ logScale X ^ w → h i ≤ X →
      let R := level δ X
      let D := validVectors k R W
      let coeff := sampledCoefficient R W F
      |preThetaMoment X W v D coeff h i - prePrimeMain X W v D coeff h i| ≤
        4 * (X : ℝ) / logScale X ^ t := by
  have hbv := eventually_preTheta_error_le δ hδ hδq k (5 * k) t w
  filter_upwards [eventually_ge_atTop 1, hbv] with X hX hBV
  intro W v h i hW hWsf hWsize hshift
  let R := level δ X
  let D := validVectors k R W
  let coeff := sampledCoefficient R W F
  have hp : ∀ d ∈ D, ∀ j, 0 < d j := fun d hd => (mem_validVectors_iff.mp hd).1
  have hR : ∀ d ∈ D, (∏ j, d j) ≤ level δ X :=
    fun d hd => (mem_validVectors_iff.mp hd).2.1
  have hsq : ∀ d ∈ D, Squarefree (∏ j, d j) :=
    fun d hd => (mem_validVectors_iff.mp hd).2.2.1
  have hcop : ∀ d ∈ D, Nat.Coprime W (∏ j, d j) :=
    fun d hd => (mem_validVectors_iff.mp hd).2.2.2
  have hcoeff : ∀ d ∈ D, |coeff d| ≤ logScale X ^ (5 * k) :=
    fun d hd => sampledCoefficient_abs_le_ambient (level_le_scale hδ.le hX) F hF hd
  exact hBV W v D coeff h i hW hWsf hWsize hp hR hsq hcop hcoeff hshift

/-- Unconditional mass remainder for the same concrete coefficient family.
No squarefreeness or reducedness condition on `W` is needed for this
unweighted estimate. -/
theorem eventually_sampled_preMass_error_le
    (δ : ℝ) (hδ : 0 < δ) (hδq : δ < 1 / 4)
    (k t w : ℕ) (F : (Fin k → ℝ) → ℝ)
    (hF : ∀ x, 0 ≤ F x ∧ F x ≤ 1) :
    ∀ᶠ X : ℕ in atTop, ∀ (W v : ℕ) (h : Fin k → ℕ),
      0 < W → (W : ℝ) ≤ logScale X ^ w →
      let R := level δ X
      let D := validVectors k R W
      let coeff := sampledCoefficient R W F
      |preMass X W v D coeff h - preMassMain X W v D coeff h| ≤
        (X : ℝ) / logScale X ^ t := by
  have hm := eventually_preMass_error_le δ hδ hδq k (5 * k) t w
  filter_upwards [eventually_ge_atTop 1, hm] with X hX hmass
  intro W v h hW hWsize
  let R := level δ X
  let D := validVectors k R W
  let coeff := sampledCoefficient R W F
  have hp : ∀ d ∈ D, ∀ j, 0 < d j := fun d hd => (mem_validVectors_iff.mp hd).1
  have hR : ∀ d ∈ D, (∏ j, d j) ≤ level δ X :=
    fun d hd => (mem_validVectors_iff.mp hd).2.1
  have hcoeff : ∀ d ∈ D, |coeff d| ≤ logScale X ^ (5 * k) :=
    fun d hd => sampledCoefficient_abs_le_ambient (level_le_scale hδ.le hX) F hF hd
  exact hmass W v D coeff h hW hWsize hp hR hcoeff

#print axioms logScale_mono_nat
#print axioms level_le_scale
#print axioms sampledCoefficient_abs_le_ambient
#print axioms eventually_sampled_preTheta_error_le
#print axioms eventually_sampled_preMass_error_le

end Maynard.SampledRemainders
