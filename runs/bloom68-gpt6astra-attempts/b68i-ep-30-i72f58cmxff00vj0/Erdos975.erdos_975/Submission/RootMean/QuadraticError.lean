import Submission.RootMean.BalancedDivisorWindow
import Submission.RootMean.QuadraticGrowth

/-!
# The linear quadratic pairing error

For an eventually positive integer quadratic, the difference between the full
divisor sum and twice the small-divisor sum is `O(X)`, provided the unweighted
root-count sum is `O(X)`. The latter hypothesis is already proved for every
nonconstant irreducible integer polynomial.
-/

set_option autoImplicit false

open Polynomial Filter Finset Asymptotics
open scoped Topology ArithmeticFunction.sigma

namespace RootMean975

/-- A finite-initial-segment correction and a balanced-window majorant for the
quadratic pairing error. The estimate needs no irreducibility or analytic input. -/
theorem quadratic_pairing_error_bound (f : ℤ[X]) (hd : f.natDegree = 2)
    (hpos : ∀ᶠ n : ℤ in atTop, 1 ≤ f.eval n) :
    ∃ C : ℕ, 1 ≤ C ∧ ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ x : ℝ in atTop,
      |Linear975.S f x - 2 * MiddleReduction975.smallSum f x| ≤
        B + ∑ n ∈ Iic ⌊x⌋₊, ((balancedDivisors f C 2 n).card : ℝ) := by
  obtain ⟨C, hC, hbounds⟩ := exists_quadratic_value_bounds f hd hpos
  let a : ℕ → ℝ := fun n => (σ 0 ⌊f.eval (n : ℤ)⌋₊ : ℝ) -
    2 * ((DivisorPartition975.smallDivisors ⌊f.eval (n : ℤ)⌋₊ n).card : ℝ)
  let b : ℕ → ℝ := fun n => ((balancedDivisors f C 2 n).card : ℝ)
  have hab : ∀ᶠ n : ℕ in atTop, |a n| ≤ b n := by
    filter_upwards [hbounds] with n hn
    have h := card_divisors_sub_twice_small_le_window hn.1 hC (by norm_num : 1 ≤ 2)
      hn.2.2.1 hn.2.2.2
    rw [divisor_window_eq_balancedDivisors f C 2 n hn.2.1] at h
    simpa only [a, b, ArithmeticFunction.sigma_zero_apply] using h
  obtain ⟨B, hB, hb⟩ := partial_sums_abs_le_of_eventually
    (a := a) (b := b) (fun _ => Nat.cast_nonneg _) hab
  refine ⟨C, hC, B, hB, ?_⟩
  filter_upwards [hb] with x hx
  simpa only [a, b, sum_sub_distrib, ← mul_sum,
    Linear975.S, MiddleReduction975.smallSum] using hx

/-- Elementary quadratic bridge, conditional only on the linear root-count
bound: `S(f) = 2 smallSum(f) + O_f(X)`. -/
theorem quadratic_pairing_error_isBigO_of_root_bound (f : ℤ[X])
    (hd : f.natDegree = 2) (hpos : ∀ᶠ n : ℤ in atTop, 1 ≤ f.eval n)
    (hO : (fun x : ℝ => ∑ d ∈ Icc 1 ⌊x⌋₊, (rho f d : ℝ)) =O[atTop]
      (fun x : ℝ => x)) :
    (fun x : ℝ => Linear975.S f x - 2 * MiddleReduction975.smallSum f x)
      =O[atTop] (fun x : ℝ => x) := by
  obtain ⟨C, hC, B, hB, hbound⟩ := quadratic_pairing_error_bound f hd hpos
  obtain ⟨D, hD⟩ := (balanced_window_sum_isBigO f C 2 hC hO).bound
  apply IsBigO.of_bound (B + D)
  filter_upwards [hbound, hD, eventually_ge_atTop (1 : ℝ)] with x hx hxD hx1
  have hx0 : 0 ≤ x := by linarith
  have hw0 : 0 ≤ ∑ n ∈ Iic ⌊x⌋₊, ((balancedDivisors f C 2 n).card : ℝ) :=
    sum_nonneg (fun _ _ => Nat.cast_nonneg _)
  rw [Real.norm_eq_abs, abs_of_nonneg hw0, Real.norm_eq_abs, abs_of_nonneg hx0] at hxD
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hx0]
  nlinarith [mul_le_mul_of_nonneg_left hx1 hB]

/-- The quadratic pairing error is unconditionally linear for irreducible
integer quadratics satisfying eventual positivity. -/
theorem quadratic_pairing_error_isBigO (f : ℤ[X]) (hd : f.natDegree = 2)
    (hf : Irreducible f) (hpos : ∀ᶠ n : ℤ in atTop, 1 ≤ f.eval n) :
    (fun x : ℝ => Linear975.S f x - 2 * MiddleReduction975.smallSum f x)
      =O[atTop] (fun x : ℝ => x) := by
  obtain ⟨_, _, hO, _⟩ := rootMeanInput_of_irreducible hf (by omega)
  exact quadratic_pairing_error_isBigO_of_root_bound f hd hpos hO

end RootMean975
