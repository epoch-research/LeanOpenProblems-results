import Submission.Erdos975MiddleExistenceReduction
import Submission.Erdos975Cubic

/-!
# Nonvacuous instances of the higher-degree reduction

The Selmer polynomials supply admissible examples in every degree at least
three.  The cubic specializes the abstract middle count to the entirely
explicit divisor band `n < q ≤ n² - 2`.  No convergence of this middle
count is asserted here.
-/

open Polynomial Filter Finset Topology Nat
namespace Erdos975MiddleReductionExamples

open Erdos975QuadraticTransferGrowth Erdos975DiagonalRootReduction
open Erdos975MiddlePairingReduction Erdos975MiddleExistenceReduction

/-- Every Selmer polynomial of degree at least three is a nonvacuous instance
of the existence-only reduction. -/
theorem selmer_family_reduction (d : ℕ) (hd : 3 ≤ d) :
    (∃ c > (0 : ℝ), Tendsto (fun x : ℝ ↦
      Erdos975.Erdos975Sum (X ^ d - X - 1 : ℤ[X]) x / (x * Real.log x))
      atTop (𝓝 c)) ↔
    (∃ v ≥ (0 : ℝ), Tendsto (fun N : ℕ ↦
      diagonalMiddleSum (X ^ d - X - 1 : ℤ[X]) N / ((N : ℝ) * Real.log (N : ℝ)))
      atTop (𝓝 v)) := by
  have hdegree : 3 ≤ (X ^ d - X - 1 : ℤ[X]).natDegree := by
    rw [Erdos975Diagnostic.selmer_natDegree d (by omega)]
    exact hd
  have ha := Erdos975Diagnostic.selmer_admissible d (by omega)
  exact higher_degree_existence_only_reduction _ hdegree ha.2.1 ha.2.2

/-- The specification's truncated value agrees with the usual natural
formula for the admissible Selmer cubic. -/
theorem cubic_value_eq (n : ℕ) :
    value (X ^ 3 - X - 1 : ℤ[X]) n = Erdos975Cubic.value n := by
  unfold value Erdos975Cubic.value
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
  exact Erdos975Cubic.nat_cubic_toNat n

/-- The general moving middle agrees exactly with the prior cubic middle. -/
theorem cubic_middle_eq (n : ℕ) :
    diagonalMiddle (X ^ 3 - X - 1 : ℤ[X]) n = Erdos975Cubic.diagonalMiddle n := by
  unfold diagonalMiddle Erdos975CutoffSmoothing.middle Erdos975Cubic.diagonalMiddle
  rw [cubic_value_eq]

/-- For every `n`, including the initial exceptional inputs, the cubic
middle divisors form the explicit natural band `n < q ≤ n² - 2`. -/
theorem cubic_middle_eq_explicit_band (n : ℕ) :
    diagonalMiddle (X ^ 3 - X - 1 : ℤ[X]) n =
      (((n ^ 3 - n - 1).divisors).filter (fun q ↦ n < q ∧ q ≤ n ^ 2 - 2)).card := by
  rw [cubic_middle_eq]
  by_cases hn : 2 ≤ n
  · simpa only [Erdos975Cubic.value] using Erdos975Cubic.cubic_diagonal_middle_range n hn
  · have h : n = 0 ∨ n = 1 := by omega
    rcases h with rfl | rfl <;>
      simp [Erdos975Cubic.diagonalMiddle, Erdos975Cubic.value]

/-- The input `n = 1` is a genuine exceptional prefix: although the
truncated polynomial value is zero, its integer value is `-1` and one
positive small divisor is counted. -/
theorem cubic_small_at_one :
    diagonalSmall (X ^ 3 - X - 1 : ℤ[X]) 1 = 1 := by
  classical
  have hset : Ioc (0 : ℕ) 1 = {1} := by decide
  simp [diagonalSmall, hset, Finset.filter_singleton]

/-- The signed pairing residual at the exceptional cubic input `n = 1`. -/
theorem cubic_pairingResidual_at_one :
    pairingResidual (X ^ 3 - X - 1 : ℤ[X]) 1 = -2 := by
  have hv : value (X ^ 3 - X - 1 : ℤ[X]) 1 = 0 := by
    rw [cubic_value_eq]
    decide
  have hm : diagonalMiddle (X ^ 3 - X - 1 : ℤ[X]) 1 = 0 := by
    simp [diagonalMiddle, Erdos975CutoffSmoothing.middle, hv]
  simp [pairingResidual, cubic_small_at_one, hv, hm]

/-- The eventual constant in the cubic pairing is explicitly `-2`, due to
the exceptional value `f(1) = -1` and the convention for `f(0)`. -/
theorem cubic_exact_diagonal_pairing (N : ℕ) (hN : 2 ≤ N) :
    Erdos975.Erdos975Sum (X ^ 3 - X - 1 : ℤ[X]) (N : ℝ) =
      2 * diagonalSmallSum (X ^ 3 - X - 1 : ℤ[X]) N +
        diagonalMiddleSum (X ^ 3 - X - 1 : ℤ[X]) N - 2 := by
  let f : ℤ[X] := X ^ 3 - X - 1
  have hr1 : pairingResidual f 1 = -2 := cubic_pairingResidual_at_one
  have htail : ∀ n : ℕ, 2 ≤ n → n * n < value f n := by
    intro n hn
    dsimp [f]
    rw [cubic_value_eq]
    exact Erdos975Cubic.cubic_value_gt_square n hn
  have hr2 : pairingResidual f 2 = 0 := pairingResidual_eq_zero f 2 (htail 2 (by omega))
  have hv0 : value f 0 = 0 := by
    dsimp [f]
    rw [cubic_value_eq]
    decide
  have hs : (∑ n ∈ Ioc 0 2, pairingResidual f n) = -2 := by
    have hset : Ioc (0 : ℕ) 2 = {1, 2} := by decide
    rw [hset]
    simp [hr1, hr2]
  have hpair := spec_sum_eq_paired_add_residual f N
  rw [pairingResidual_sum_stable f N 2 hN htail, hs, hv0] at hpair
  simpa [f, sub_eq_add_neg] using hpair

/-- The cubic middle range is genuinely nonempty: at `n = 5`, the two
middle divisors of `5³ - 5 - 1 = 119` are `7` and `17`. -/
theorem cubic_middle_at_five :
    diagonalMiddle (X ^ 3 - X - 1 : ℤ[X]) 5 = 2 := by
  rw [cubic_middle_eq_explicit_band]
  decide

/-- An explicit cubic instance entirely in natural arithmetic.  This is an
iff, not a claim that either side has been proved. -/
theorem selmer_cubic_natural_reduction :
    (∃ c > (0 : ℝ), Tendsto (fun N : ℕ ↦
      (∑ n ≤ N, ((n ^ 3 - n - 1).divisors.card : ℝ)) /
        ((N : ℝ) * Real.log (N : ℝ))) atTop (𝓝 c)) ↔
    (∃ v ≥ (0 : ℝ), Tendsto (fun N : ℕ ↦
      (∑ n ∈ Ioc 0 N,
        ((((n ^ 3 - n - 1).divisors).filter (fun q ↦ n < q ∧ q ≤ n ^ 2 - 2)).card : ℝ)) /
          ((N : ℝ) * Real.log (N : ℝ))) atTop (𝓝 v)) := by
  have hreduction := selmer_family_reduction 3 (by omega)
  constructor
  · rintro ⟨c, hc, hs⟩
    have hsReal := (Erdos975Cubic.cubic_limit_iff c).2 hs
    obtain ⟨v, hv, hm⟩ := hreduction.mp ⟨c, hc, hsReal⟩
    refine ⟨v, hv, ?_⟩
    simpa only [diagonalMiddleSum, cubic_middle_eq_explicit_band] using hm
  · rintro ⟨v, hv, hm⟩
    have hm' : Tendsto (fun N : ℕ ↦
        diagonalMiddleSum (X ^ 3 - X - 1 : ℤ[X]) N / ((N : ℝ) * Real.log (N : ℝ)))
        atTop (𝓝 v) := by
      simpa only [diagonalMiddleSum, cubic_middle_eq_explicit_band] using hm
    obtain ⟨c, hc, hs⟩ := hreduction.mpr ⟨v, hv, hm'⟩
    exact ⟨c, hc, (Erdos975Cubic.cubic_limit_iff c).1 hs⟩

/-- The abstract constant for the cubic is strictly positive. -/
theorem cubic_rootMeanConstant_pos :
    0 < rootMeanConstant (X ^ 3 - X - 1 : ℤ[X]) :=
  (rootMeanConstant_properties _ Erdos975Cubic.admissible.1 Erdos975Cubic.admissible.2.1).1

/-- If the cubic's divisor-sum limit exists, its constant is at least twice
its positive root mean. -/
theorem cubic_hypothetical_limit_ge (c : ℝ)
    (hs : Tendsto (fun N : ℕ ↦
      (∑ n ≤ N, ((n ^ 3 - n - 1).divisors.card : ℝ)) /
        ((N : ℝ) * Real.log (N : ℝ))) atTop (𝓝 c)) :
    2 * rootMeanConstant (X ^ 3 - X - 1 : ℤ[X]) ≤ c := by
  have hd : 3 ≤ (X ^ 3 - X - 1 : ℤ[X]).natDegree := by
    rw [Erdos975Diagnostic.selmer_natDegree 3 (by omega)]
  exact higher_degree_hypothetical_limit_ge _ hd Erdos975Cubic.admissible.2.1
    Erdos975Cubic.admissible.2.2 c ((Erdos975Cubic.cubic_limit_iff c).2 hs)

#print axioms selmer_family_reduction
#print axioms cubic_value_eq
#print axioms cubic_middle_eq_explicit_band
#print axioms cubic_small_at_one
#print axioms cubic_pairingResidual_at_one
#print axioms cubic_exact_diagonal_pairing
#print axioms cubic_middle_at_five
#print axioms selmer_cubic_natural_reduction
#print axioms cubic_rootMeanConstant_pos
#print axioms cubic_hypothetical_limit_ge

end Erdos975MiddleReductionExamples
