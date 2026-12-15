import Submission.Maynard.SixthPrimorialCertificate
import Submission.Maynard.SixthPolignac

/-!
# A numerical density for recurring consecutive gaps

A kernel-checked finite Euler product improves the crude numerical lower bound
for the 395-dimensional strong-Polignac density.  The quantified asymptotic
and its leading symbolic constant are in `SixthPolignac`; here the only new
input is finite exact arithmetic.  We count distinct recurring gap *values*,
not prime-gap indices, and the result does not assert that every even number
is a recurring gap.
-/

open Filter Finset Set Real
open scoped Topology BigOperators

set_option maxRecDepth 65536
set_option maxHeartbeats 0

namespace Maynard.SixthEulerDensity

open Maynard.SixthPrimorialCertificate Maynard.PolignacElementaryDensity
open Maynard.SixthPolignac Maynard.PolignacMultiples Maynard.PolignacDensity
open GPY.TotientHarmonic

theorem denominator_pos : 0 < denominator := by
  unfold denominator
  apply Finset.prod_pos
  intro p hp
  have hp2 := Nat.two_le_of_mem_primesLE hp
  omega

/-- The real Euler product is the quotient of the two natural products. -/
theorem inverse_euler_product :
    (∏ p ∈ Nat.primesLE 395, inverseFactor p) = (numerator : ℝ) / denominator := by
  calc
    _ = ∏ p ∈ Nat.primesLE 395, (p : ℝ) / ((p - 1 : ℕ) : ℝ) := by
      apply Finset.prod_congr rfl
      intro p hp
      have hp2 := Nat.two_le_of_mem_primesLE hp
      rw [inverseFactor_eq p hp2, Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
    _ = (numerator : ℝ) / denominator := by
      simp [numerator, denominator, Finset.prod_div_distrib, Nat.cast_prod]

/-- A certified upper bound for `395# / φ(395#)`. -/
theorem primorial_inverse_density_lt :
    (densityWheel395 : ℝ) / (densityWheel395.totient : ℝ) < 10717 / 1000 := by
  have hden : (0 : ℝ) < denominator := by exact_mod_cast denominator_pos
  have hc : (numerator : ℝ) * 1000 < (denominator : ℝ) * 10717 := by
    exact_mod_cast euler_product_certificate
  rw [densityWheel395, totient_ratio_eq_product _ (primorial_pos _), primeFactors_primorial]
  change (∏ p ∈ Nat.primesLE 395, inverseFactor p) < _
  rw [inverse_euler_product]
  apply (div_lt_iff₀ hden).2
  linarith

/-- The symbolic density coefficient is strictly larger than `1/4223`. -/
theorem densityCoefficient395_gt_one_over_4223 :
    1 / (4223 : ℝ) < densityCoefficient395 := by
  have hw : (0 : ℝ) < densityWheel395 := by exact_mod_cast primorial_pos 395
  have hφ : (0 : ℝ) < densityWheel395.totient := by
    exact_mod_cast Nat.totient_pos.mpr (primorial_pos 395)
  have hden : 0 < 394 * ((densityWheel395 : ℝ) / densityWheel395.totient) :=
    mul_pos (by norm_num) (div_pos hw hφ)
  have hdenlt : 394 * ((densityWheel395 : ℝ) / densityWheel395.totient) < 4223 := by
    linarith [primorial_inverse_density_lt]
  have heq : densityCoefficient395 =
      1 / (394 * ((densityWheel395 : ℝ) / densityWheel395.totient)) := by
    dsimp [densityCoefficient395]
    field_simp
  rw [heq]
  exact one_div_lt_one_div_of_lt hden hdenlt

/-- For each fixed `q > 0`, distinct recurring consecutive gaps divisible by
`q` have an eventual density of at least `1/(4223*q)`. -/
theorem divisible_positive_density_4223 (q : ℕ) (hq : 0 < q) :
    ∀ᶠ X : ℕ in atTop,
      (1 : ℝ) / (4223 * (q : ℝ)) ≤ (divisibleCount q X : ℝ) / (X : ℝ) := by
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  let ε : ℝ := (densityCoefficient395 - 1 / 4223) / (q : ℝ)
  have hε : 0 < ε := div_pos (sub_pos.mpr densityCoefficient395_gt_one_over_4223) hqr
  have heq : densityCoefficient395 / (q : ℝ) - ε = 1 / (4223 * (q : ℝ)) := by
    dsimp [ε]
    rw [sub_div]
    ring
  filter_upwards [Maynard.SixthPolignac.divisible_positive_lower_density q hq ε hε] with X hX
  simpa only [heq] using hX

/-- In particular, all distinct strong Polignac numbers have eventual density
at least `1/4223`. -/
theorem polignac_positive_density_4223 :
    ∀ᶠ X : ℕ in atTop, (1 : ℝ) / 4223 ≤ (polignacCount X : ℝ) / (X : ℝ) := by
  have hs : divisibleSet 1 = polignacSet := by
    ext d
    simp [divisibleSet, polignacSet]
  have heq (X : ℕ) : divisibleCount 1 X = polignacCount X := by
    unfold divisibleCount polignacCount
    rw [hs]
  filter_upwards [divisible_positive_density_4223 1 (by norm_num)] with X hX
  simpa [heq] using hX

#print axioms inverse_euler_product
#print axioms primorial_inverse_density_lt
#print axioms densityCoefficient395_gt_one_over_4223
#print axioms divisible_positive_density_4223
#print axioms polignac_positive_density_4223

end Maynard.SixthEulerDensity
