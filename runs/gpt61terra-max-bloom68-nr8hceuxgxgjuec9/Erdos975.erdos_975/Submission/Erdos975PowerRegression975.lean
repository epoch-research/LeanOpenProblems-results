import Submission.Erdos975RealPowerDiscard975

/-!
# Regression checks for the large-prime-power exceptional set

These examples cover powers larger than the input cutoff, negative polynomial
values, integer/real square-root rounding, integral cutoff compatibility, and
a concrete irreducible polynomial.  The axiom checks audit the main results.
-/

open Polynomial Filter Finset
open scoped Topology
open Erdos975PowerExceptional975 Erdos975PowerDiscard975
open Erdos975PowerTail975 Erdos975RealPowerDiscard975 Erdos975Landreau975

-- The original power 2^9 is far above N=16; reduction still finds an
-- admissible covering power with exponent at least two.
example : ∃ j : ℕ, 2 ≤ j ∧ j ≤ 9 ∧ 2 ^ j ≤ 16 ∧ (4 : ℝ) ≤ ((2 ^ j : ℕ) : ℝ) := by
  exact reduce_proper_power_to_cutoff 16 2 9 4 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

-- The unbounded original prime power really is permitted by the definition.
example : 1 ∈ largePowerInputs (X + C (511 : ℤ)) 16 4 := by
  classical
  change 1 ∈ (Ioc (0 : ℕ) 16).filter (fun n : ℕ ↦ ∃ p k : ℕ,
    p.Prime ∧ p ^ 2 ≤ 16 ∧ 2 ≤ k ∧ (4 : ℝ) ≤ ((p ^ k : ℕ) : ℝ) ∧
      ((p ^ k : ℕ) : ℤ) ∣ (X + C (511 : ℤ)).eval (n : ℤ))
  refine mem_filter.mpr ⟨by norm_num, 2, 9, Nat.prime_two, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]

-- A negative value is included rather than lost to natural-floor truncation.
example : 2 ∈ largePowerInputs (X - C (50 : ℤ)) 100 10 := by
  classical
  change 2 ∈ (Ioc (0 : ℕ) 100).filter (fun n : ℕ ↦ ∃ p k : ℕ,
    p.Prime ∧ p ^ 2 ≤ 100 ∧ 2 ≤ k ∧ (10 : ℝ) ≤ ((p ^ k : ℕ) : ℝ) ∧
      ((p ^ k : ℕ) : ℤ) ∣ (X - C (50 : ℤ)).eval (n : ℤ))
  refine mem_filter.mpr ⟨by norm_num, 2, 4, Nat.prime_two, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]

-- Exact prime-square/real-square-root rounding, including both directions.
example : (3 : ℝ) ≤ (10 : ℝ) ^ (1 / (2 : ℝ)) :=
  (nat_square_le_iff_real_half_power 3 10).mp (by norm_num)
example : ¬ ((4 : ℝ) ≤ (15 : ℝ) ^ (1 / (2 : ℝ))) := by
  intro h
  have h' := (nat_square_le_iff_real_half_power 4 15).mpr h
  norm_num at h'

-- Real and natural definitions coincide at every integral endpoint.
example (f : ℤ[X]) : realExceptionalInputs f (17 : ℝ) = sourceExceptionalInputs f 17 :=
  realExceptionalInputs_natCast f 17
example (f : ℤ[X]) : realExceptionalInputs f (0 : ℝ) = sourceExceptionalInputs f 0 := by
  simpa using realExceptionalInputs_natCast f 0

-- Confirm that the linear polynomial specialization uses the full result.
example (a : ℝ) : ∀ᶠ x : ℝ in atTop,
    (∑ n ∈ realExceptionalInputs (X : ℤ[X]) x,
      (tau ((X : ℤ[X]).eval (n : ℤ)).natAbs : ℝ)) ≤ x / (Real.log x) ^ a := by
  exact real_abs_weight_eventually_le_real_irreducible (X : ℤ[X]) (by simp)
    Polynomial.irreducible_X a

#print axioms Erdos975RealPowerDiscard975.real_card_and_spec_weight_explicit
#print axioms Erdos975RealPowerDiscard975.real_abs_weight_eventually_le_real_irreducible
#print axioms Erdos975RealPowerDiscard975.mem_realExceptionalInputs_natAbs_iff
#print axioms Erdos975PowerExceptional975.reduce_proper_power_to_cutoff
#print axioms Erdos975PowerTail975.properPowerReciprocal_le_log_sq
