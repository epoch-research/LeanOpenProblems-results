import Mathlib
import Mathlib.Util.AssertNoSorry

/-! A finite inequality used in the interval-sieve variance calculation. -/

open Finset
open scoped BigOperators

namespace Erdos970VarianceTriangle

lemma sum_first (m : ℕ) :
    2 * (∑ j ∈ Finset.range m, ((j : ℝ) + 1)) = (m : ℝ) * ((m : ℝ) + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    push_cast
    nlinarith

/-- The triangular-weight inequality; it even holds without sign assumptions
on `N` and `h`, when the finite sum is taken without truncation. -/
theorem triangular_sum_le (N h : ℝ) (m : ℕ) :
    2*h * (∑ j ∈ Finset.range m, (N - ((j : ℝ) + 1)*h)) ≤ N^2 := by
  have hid : (∑ j ∈ Finset.range m, (N - ((j : ℝ) + 1)*h)) =
      (m:ℝ)*N - (∑ j ∈ Finset.range m, ((j : ℝ) + 1))*h := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
    simp
  rw [hid]
  have hsum := congrArg (fun x : ℝ => h^2*x) (sum_first m)
  have hs := sq_nonneg (N - (m : ℝ)*h)
  have hh : 0 ≤ (m : ℝ)*h^2 := mul_nonneg (Nat.cast_nonneg _) (sq_nonneg h)
  nlinarith

/-- Natural-number version: the first `m` positive multiples of `h` lie at
or below `N`, so natural subtraction agrees with real subtraction. -/
theorem triangular_nat_sum_le (N h m : ℕ) (hm : m*h ≤ N) :
    2*h * (∑ j ∈ Finset.range m, (N - (j+1)*h)) ≤ N^2 := by
  have hsum : ((∑ j ∈ Finset.range m, (N - (j+1)*h) : ℕ) : ℝ) =
      ∑ j ∈ Finset.range m, ((N:ℝ) - ((j:ℝ)+1)*(h:ℝ)) := by
    rw [Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have hjle : j+1 ≤ m := by have := Finset.mem_range.mp hj; omega
    have hh : (j+1)*h ≤ N := (Nat.mul_le_mul_right h hjle).trans hm
    rw [Nat.cast_sub hh]
    push_cast
    rfl
  have hreal := triangular_sum_le (N:ℝ) (h:ℝ) m
  rw [← hsum] at hreal
  exact_mod_cast hreal

/-- For `h > 0`, the triangular sum over positive multiples of `h` below `N`. -/
def gapTriangle (N h : ℕ) : ℕ :=
  ∑ j ∈ Finset.range ((N-1)/h), (N - (j+1)*h)

/-- The exact arithmetic inequality used in the interval variance bound. -/
theorem gapTriangle_bound (N h : ℕ) : 2*h * gapTriangle N h ≤ N^2 := by
  unfold gapTriangle
  apply triangular_nat_sum_le
  exact (Nat.div_mul_le_self (N-1) h).trans (Nat.sub_le N 1)

/-- The local product identity for the interval-variance calculation. -/
theorem variance_local_factor (x : ℝ) (hx : x ≠ 0) (hx2 : x - 2 ≠ 0) :
    (1 - 2/x) * (1 + 1/(x*(x-2))) = (1 - 1/x)^2 := by
  field_simp
  ring

assert_no_sorry variance_local_factor
#print axioms variance_local_factor

assert_no_sorry triangular_sum_le
assert_no_sorry triangular_nat_sum_le
assert_no_sorry gapTriangle_bound
#print axioms gapTriangle_bound
#print axioms triangular_sum_le
#print axioms triangular_nat_sum_le

end Erdos970VarianceTriangle
