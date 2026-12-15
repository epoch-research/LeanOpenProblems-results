import Submission.Spec
import Submission.Erdos975QuadraticDivisor

/-!
# The `X² + 1` instance of Erdős problem 975

The root mean and elementary divisor pairing give the precise divisor-sum
asymptotic for this polynomial.  This file uses the specification's sum
definition, but **not** either admitted specification declaration.
-/

open Filter Real Polynomial Finset Topology Asymptotics
open scoped ArithmeticFunction.sigma

namespace Erdos975QuadraticSpec

open Erdos975QuadraticDivisor


/-- `X²+1` satisfies all hypotheses of the specification. -/
theorem polynomial_admissible :
    (X ^ 2 + 1 : ℤ[X]).natDegree ≠ 0 ∧ Irreducible (X ^ 2 + 1 : ℤ[X]) ∧
    (∀ᶠ z : ℤ in atTop, 1 ≤ (X ^ 2 + 1 : ℤ[X]).eval z) := by
  have h4 : cyclotomic 4 ℤ = (X ^ 2 + 1 : ℤ[X]) := by
    have hc := cyclotomic_prime_pow_eq_geom_sum (R := ℤ) (n := 1) Nat.prime_two
    norm_num [Finset.sum_range_succ] at hc
    simpa only [add_comm] using hc
  have h := (cyclotomic.irreducible (n := 4) (by decide))
  rw [h4] at h
  refine ⟨?_, h, ?_⟩
  · rw [← h4, natDegree_cyclotomic]
    decide
  · filter_upwards [] with z
    simp only [eval_add, eval_pow, eval_X, eval_one]
    nlinarith [sq_nonneg z]

/-- The specification's sum is the ordinary sum of divisor counts of `n²+1`. -/
lemma sum_eq_divisorSum (x : ℝ) :
    Erdos975.Erdos975Sum (X ^ 2 + 1 : ℤ[X]) x = divisorSum ⌊x⌋₊ := by
  simp only [Erdos975.Erdos975Sum, divisorSum, value, Nat.floor_int,
    eval_add, eval_pow, eval_X, eval_one, ArithmeticFunction.sigma_zero_apply]
  apply Finset.sum_congr rfl
  intro n hn
  have hcast : ((n : ℤ) ^ 2 + 1) = ((n ^ 2 + 1 : ℕ) : ℤ) := by push_cast; rfl
  rw [hcast, Int.toNat_natCast]

/-- Exact quadratic case of the specification, with real cutoff. -/
theorem erdos975_X_sq_plus_one_exact :
    Tendsto (fun x : ℝ ↦ Erdos975.Erdos975Sum (X ^ 2 + 1 : ℤ[X]) x /
      (x * Real.log x)) atTop (𝓝 (3 / Real.pi)) := by
  have hnat := divisorSum_mean_exact.comp (tendsto_nat_floor_atTop (α := ℝ))
  have hfloor : (fun x : ℝ ↦ (⌊x⌋₊ : ℝ)) ~[atTop] (fun x : ℝ ↦ x) :=
    Asymptotics.isEquivalent_nat_floor
  have hden := hfloor.mul (hfloor.log (tendsto_id : Tendsto (fun x : ℝ ↦ x) atTop atTop))
  have hnorm := (Asymptotics.IsEquivalent.refl (u := fun x : ℝ ↦ divisorSum ⌊x⌋₊)).div hden
  have hreal := hnorm.tendsto_nhds hnat
  change Tendsto (fun x : ℝ ↦ divisorSum ⌊x⌋₊ / (x * Real.log x))
    atTop (𝓝 (3 / Real.pi)) at hreal
  simpa only [sum_eq_divisorSum] using hreal

/-- The specification's requested positive-existence conclusion for `X²+1`. -/
theorem erdos975_X_sq_plus_one :
    ∃ c > (0 : ℝ), Tendsto (fun x : ℝ ↦
      Erdos975.Erdos975Sum (X ^ 2 + 1 : ℤ[X]) x / (x * Real.log x)) atTop (𝓝 c) :=
  ⟨3 / Real.pi, div_pos (by norm_num) Real.pi_pos, erdos975_X_sq_plus_one_exact⟩


/-- The complete admissible quadratic instance: hypotheses and positive
conclusion. -/
theorem erdos975_X_sq_plus_one_complete :
    (X ^ 2 + 1 : ℤ[X]).natDegree ≠ 0 ∧ Irreducible (X ^ 2 + 1 : ℤ[X]) ∧
    (∀ᶠ z : ℤ in atTop, 1 ≤ (X ^ 2 + 1 : ℤ[X]).eval z) ∧
    ∃ c > (0 : ℝ), Tendsto (fun x : ℝ ↦
      Erdos975.Erdos975Sum (X ^ 2 + 1 : ℤ[X]) x / (x * Real.log x)) atTop (𝓝 c) :=
  ⟨polynomial_admissible.1, polynomial_admissible.2.1,
    polynomial_admissible.2.2, erdos975_X_sq_plus_one⟩

#print axioms polynomial_admissible
#print axioms sum_eq_divisorSum
#print axioms erdos975_X_sq_plus_one_exact
#print axioms erdos975_X_sq_plus_one
#print axioms erdos975_X_sq_plus_one_complete
end Erdos975QuadraticSpec
