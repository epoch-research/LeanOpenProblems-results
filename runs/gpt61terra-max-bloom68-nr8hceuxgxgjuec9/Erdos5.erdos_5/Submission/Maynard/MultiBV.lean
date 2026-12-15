import Submission.Maynard.MultiMultiplicity
import Submission.GPY.UnconditionalDistribution

/-!
# Unconditional BV control of multidimensional prime-moment errors

For a fixed number of tuple coordinates, product-squarefree divisor support,
product cutoff `∏ dᵢ ≤ R = X^(1/4-δ)`, and coefficients bounded by a fixed
power of `1+log X`, the exact prime-log moment differs from its explicit
local main term by `O(X/(1+log X)^t)` for any fixed `t`.  The constants and
eventual threshold are uniform in the support, coefficients, tuple, and
selected coordinate (the selected shift may be as large as `X`).

This is an unconditional error estimate from the verified fixed-power
Bombieri–Vinogradov theorem; it does *not* evaluate the local main term.
-/

open Filter Finset Real
open scoped Topology BigOperators

namespace Maynard.MultiBV

open Maynard.MultiSieve Maynard.MultiProgressions Maynard.MultiMultiplicity
open GPY.Bridge GPY.ScaleBounds GPY.BVEndpoint GPY.BVQuantitative GPY.MaximalError

/-- Coarse exponent for the vector-pair multiplicity. -/
def multiplicityExponent (k : ℕ) : ℕ := (2 ^ (2 * k)) ^ 2

/-- Fixed logarithmic saving in BV sufficient for the desired final saving. -/
def bvSaving (k b t : ℕ) : ℕ := 4 * b + multiplicityExponent k + 2 + 2 * t

/-- Finite Cauchy bound with all multidimensional multiplicities evaluated. -/
theorem thetaMoment_error_sq_le_explicit {k R X H : ℕ}
    (D : Finset (Fin k → ℕ)) (coeff : (Fin k → ℕ) → ℝ)
    (h : Fin k → ℕ) (i : Fin k) (B : ℝ)
    (hpos : ∀ d ∈ D, ∀ j, 0 < d j)
    (hR : ∀ d ∈ D, (∏ j, d j) ≤ R)
    (hsq : ∀ d ∈ D, Squarefree (∏ j, d j))
    (hB : 0 ≤ B) (hcoeff : ∀ d ∈ D, |coeff d| ≤ B)
    (hRX : R ^ 2 ≤ X) (hX : 1 ≤ X) (hH : H ≤ X) (hi : h i ≤ H) :
    (thetaMoment X D coeff h i - primeMain X D coeff h i) ^ 2 ≤
      (B ^ 4 * (1 + Real.log ((R ^ 2 : ℕ) : ℝ)) ^ multiplicityExponent k) *
        (trivialConstant X * ∑ q ∈ Finset.Icc 1 (R ^ 2), maximalError X H q) := by
  have hcs := thetaMoment_error_sq_le D coeff h i hpos hR hRX hX hH hi
  have hmult := modulusWeight_harmonic_le D coeff (R ^ 2) B hB hcoeff hsq
  have hsum : 0 ≤ ∑ q ∈ Finset.Icc 1 (R ^ 2), maximalError X H q :=
    Finset.sum_nonneg (fun q hq => maximalError_nonneg X H q)
  exact hcs.trans (mul_le_mul_of_nonneg_right hmult
    (mul_nonneg (trivialConstant_nonneg X) hsum))

/-- A quantitative endpoint-BV estimate implies a uniform prime-moment
error for *all* squarefree product-supported vector coefficients. -/
theorem theta_error_le_of_endpoint_bound {k b t R X : ℕ}
    (D : Finset (Fin k → ℕ)) (coeff : (Fin k → ℕ) → ℝ)
    (h : Fin k → ℕ) (i : Fin k)
    (hX : 1 ≤ X) (hR1 : 1 ≤ R) (hRX : R ^ 2 ≤ X) (hi : h i ≤ X)
    (hpos : ∀ d ∈ D, ∀ j, 0 < d j)
    (hR : ∀ d ∈ D, (∏ j, d j) ≤ R)
    (hsq : ∀ d ∈ D, Squarefree (∏ j, d j))
    (hcoeff : ∀ d ∈ D, |coeff d| ≤ logScale X ^ b)
    (hBV : (∑ q ∈ Finset.Icc 1 (R ^ 2), endpointMax (3 * X) q) ≤
      (X : ℝ) / logScale X ^ bvSaving k b t) :
    |thetaMoment X D coeff h i - primeMain X D coeff h i| ≤
      4 * (X : ℝ) / logScale X ^ t := by
  let L := logScale X
  let P : ℕ := 4 * b + multiplicityExponent k
  let V : ℕ := bvSaving k b t
  let Δ := thetaMoment X D coeff h i - primeMain X D coeff h i
  let E : ℝ := ∑ q ∈ Finset.Icc 1 (R ^ 2), maximalError X X q
  have hXp : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hL : 1 ≤ L := logScale_ge_one X
  have hLp : 0 < L := by linarith
  have hV : V = P + 2 + 2 * t := by dsimp [V, P, bvSaving]
  have hR2pos : (0 : ℝ) < (R ^ 2 : ℕ) := by
    exact_mod_cast (show 0 < R ^ 2 by positivity)
  have hlogR2le : 1 + Real.log ((R ^ 2 : ℕ) : ℝ) ≤ L := by
    have hl := Real.log_le_log hR2pos (show ((R ^ 2 : ℕ) : ℝ) ≤ X by exact_mod_cast hRX)
    dsimp [L, logScale]
    linarith
  have hlogR2nonneg : 0 ≤ 1 + Real.log ((R ^ 2 : ℕ) : ℝ) := by
    have hl := Real.log_natCast_nonneg (R ^ 2)
    linarith
  have hfactor : (L ^ b) ^ 4 *
      (1 + Real.log ((R ^ 2 : ℕ) : ℝ)) ^ multiplicityExponent k ≤ L ^ P := by
    calc
      _ ≤ (L ^ b) ^ 4 * L ^ multiplicityExponent k := by gcongr
      _ = L ^ P := by
        dsimp [P]
        rw [← pow_mul, ← pow_add]
        congr 1
        omega
  have hE0 : 0 ≤ E := by
    dsimp [E]
    exact Finset.sum_nonneg (fun q hq => maximalError_nonneg X X q)
  have hE : E ≤ 2 * ((X : ℝ) / L ^ V) := by
    calc
      _ ≤ 2 * ∑ q ∈ Finset.Icc 1 (R ^ 2), endpointMax (3 * X) q :=
        sum_maximalError_le_endpointMax X X (R ^ 2) le_rfl
      _ ≤ 2 * ((X : ℝ) / L ^ V) := mul_le_mul_of_nonneg_left hBV (by norm_num)
  have hC := trivialConstant_le X hX
  have hcs := thetaMoment_error_sq_le_explicit D coeff h i (L ^ b)
    hpos hR hsq (pow_nonneg hLp.le _) hcoeff hRX hX le_rfl hi
  change Δ ^ 2 ≤ _ at hcs
  have hcs' : Δ ^ 2 ≤ L ^ P * ((5 * (X : ℝ) * L ^ 2) *
      (2 * ((X : ℝ) / L ^ V))) := by
    calc
      _ ≤ _ := hcs
      _ ≤ L ^ P * ((5 * (X : ℝ) * L ^ 2) * (2 * ((X : ℝ) / L ^ V))) := by
        gcongr
        exact mul_nonneg (trivialConstant_nonneg X) hE0
  have heq : L ^ P * ((5 * (X : ℝ) * L ^ 2) * (2 * ((X : ℝ) / L ^ V))) =
      10 * (X : ℝ) ^ 2 / (L ^ t) ^ 2 := by
    rw [hV, pow_add, pow_add, pow_mul]
    field_simp
    <;> ring
  rw [heq] at hcs'
  have hbound : 0 ≤ 4 * (X : ℝ) / L ^ t := by positivity
  apply abs_le_of_sq_le_sq _ hbound
  calc
    Δ ^ 2 ≤ 10 * (X : ℝ) ^ 2 / (L ^ t) ^ 2 := hcs'
    _ ≤ (4 * (X : ℝ) / L ^ t) ^ 2 := by
      have hden : 0 < (L ^ t) ^ 2 := by positivity
      rw [div_pow]
      apply div_le_div_of_nonneg_right _ hden.le
      nlinarith [sq_nonneg (X : ℝ)]

/-- Unconditional, scale-uniform prime-moment remainder estimate for fixed
`k,b,t,δ`.  This is not a local main-term asymptotic. -/
theorem eventually_thetaMoment_error_le (δ : ℝ) (hδ : 0 < δ) (hδq : δ < 1 / 4)
    (k b t : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ (D : Finset (Fin k → ℕ))
      (coeff : (Fin k → ℕ) → ℝ) (h : Fin k → ℕ) (i : Fin k),
      (∀ d ∈ D, ∀ j, 0 < d j) →
      (∀ d ∈ D, (∏ j, d j) ≤ level δ X) →
      (∀ d ∈ D, Squarefree (∏ j, d j)) →
      (∀ d ∈ D, |coeff d| ≤ logScale X ^ b) → h i ≤ X →
      |thetaMoment X D coeff h i - primeMain X D coeff h i| ≤
        4 * (X : ℝ) / logScale X ^ t := by
  have hlog := tendsto_log_level_atTop δ hδq
  have hBV := GPY.UnconditionalDistribution.gpyMaxBV δ hδ hδq (bvSaving k b t)
  filter_upwards [eventually_ge_atTop 1, hlog.eventually_ge_atTop 1, hBV] with X hX hlevel hE
  have hR1 : 1 ≤ level δ X := by
    by_contra hn
    have hR0 : level δ X = 0 := by omega
    rw [hR0] at hlevel
    norm_num at hlevel
  intro D coeff h i hpos hR hsq hcoeff hi
  exact theta_error_le_of_endpoint_bound D coeff h i hX hR1
    (level_sq_le_X δ hδ.le X hX) hi hpos hR hsq hcoeff hE

#print axioms thetaMoment_error_sq_le_explicit
#print axioms theta_error_le_of_endpoint_bound
#print axioms eventually_thetaMoment_error_le

end Maynard.MultiBV
