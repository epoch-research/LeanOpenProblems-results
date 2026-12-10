import Submission.Framework
import Submission.PrimeSignBound
import Submission.SignedEnergy
import Submission.ValuationSign

/-!
# The valuation-energy bound for supported pair sums

For each support prime, use its divisibility-threshold kernel up to
`Nat.log p (2 * X)`. The kernels are positive semidefinite and have a common
switching sign across all thresholds at the fixed prime. Supported pair sums
make the sum of the kernels nonpositive off the diagonal, while the sum of the
primewise negative parts is exactly the arithmetic pair cost.

The abstract signed-energy inequality then gives `energy_le`. This file also
exports the pointwise bounds `cost_nonneg`, `log_two_le_cost`, and
`log_sub_gcd_le_cost` from `ValuationLog`.
-/

namespace SumSupport

open scoped BigOperators

namespace Valuation

lemma sum_kernel_nonpos (S : Finset ℕ) (hS : PrimeSet S) {N a b : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b)
    (hs : Supported S (a + b)) (hN : a + b ≤ N) :
    (∑ p ∈ S, kernel p (Nat.log p N) a b) ≤ 0 := by
  have hsum : a + b ≠ 0 := by omega
  have hdist : Nat.dist a b ≠ 0 := (Nat.dist_pos_of_ne hab).ne'
  have heq : (∑ p ∈ S, kernel p (Nat.log p N) a b) =
      (∑ p ∈ S, ((Nat.dist a b).factorization p : ℝ) * Real.log (p : ℝ)) -
        Real.log ((a + b : ℕ) : ℝ) := by
    rw [log_eq_sum_factorization S hsum hs, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro p hp
    rw [kernel_eq_factorization (hS p hp) ha hb hab hN]
    ring
  rw [heq]
  apply sub_nonpos.mpr
  calc
    _ ≤ Real.log (Nat.dist a b : ℝ) := sum_factorization_log_le S hdist
    _ ≤ Real.log ((a + b : ℕ) : ℝ) := by
      apply Real.log_le_log (by exact_mod_cast Nat.dist_pos_of_ne hab)
      exact_mod_cast (show Nat.dist a b ≤ a + b by unfold Nat.dist; omega)

lemma cost_eq_sum_kernel_negPart (S : Finset ℕ) (hS : PrimeSet S) {N a b : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hs : a ≠ b → Supported S (a + b))
    (hN : a + b ≤ N) :
    cost a b = ∑ p ∈ S, max (-(kernel p (Nat.log p N) a b)) 0 := by
  by_cases hab : a = b
  · subst b
    rw [cost_self]
    symm
    apply Finset.sum_eq_zero
    intro p _
    exact max_eq_right (neg_nonpos.mpr (kernel_diag_nonneg _ _ _))
  · rw [cost_eq_sum_negPart S ha hb hab (hs hab)]
    apply Finset.sum_congr rfl
    intro p hp
    rw [kernel_eq_factorization (hS p hp) ha hb hab hN]

end Valuation

/-- **Valuation-energy bound.** The ordered pair cost of a positive finite set,
whose distinct pair sums are supported on `S`, is at most
`|A| |S|² log(2X)` when its elements are bounded by the positive integer `X`.
The diagonal costs are zero. -/
theorem energy_le (A S : Finset ℕ) (X : ℕ)
    (hpos : Positive A) (hS : PrimeSet S) (hsup : SumSupported A S)
    (hXpos : 0 < X) (hX : ∀ a ∈ A, a ≤ X) :
    (∑ a ∈ A, ∑ b ∈ A, cost a b) ≤
      (A.card : ℝ) * (S.card : ℝ) ^ 2 * Real.log (2 * (X : ℝ)) := by
  classical
  let T : S → A → A → ℝ :=
    fun p a b => Valuation.kernel p (Nat.log p (2 * X)) a b
  have hpsd (p : S) (x : A → ℝ) :
      0 ≤ ∑ a, ∑ b, x a * x b * T p a b :=
    Valuation.kernel_psd (hS p p.property) _ (fun a : A => (a : ℕ)) x
  have hsigns (p : S) : ∃ σ : A → ℝ,
      (∀ a, σ a = -1 ∨ σ a = 1) ∧
      (∀ a b, σ a * σ b * T p a b = |T p a b|) := by
    refine ⟨fun a => Valuation.sign p a, fun a => Valuation.sign_mem p a, ?_⟩
    intro a b
    exact Valuation.kernel_switch (hS p p.property)
      (hpos a a.property) (hpos b b.property) _
  have hoff (a b : A) (hab : a ≠ b) : (∑ p : S, T p a b) ≤ 0 := by
    have hne : (a : ℕ) ≠ (b : ℕ) := Subtype.coe_ne_coe.mpr hab
    have hbound : (a : ℕ) + (b : ℕ) ≤ 2 * X := by
      have := hX a a.property
      have := hX b b.property
      omega
    change (∑ p : S, Valuation.kernel p (Nat.log p (2 * X)) a b) ≤ 0
    rw [Finset.sum_coe_sort S (fun p => Valuation.kernel p (Nat.log p (2 * X)) a b)]
    exact Valuation.sum_kernel_nonpos S hS (hpos a a.property) (hpos b b.property)
      hne (hsup a a.property b b.property hne) hbound
  have henergy := SignedEnergy.sum_negPart_le_card_mul_trace T hpsd hsigns hoff
  have htrace : (∑ a : A, ∑ p : S, T p a a) ≤
      (A.card : ℝ) * (S.card : ℝ) * Real.log (2 * (X : ℝ)) := by
    calc
      _ ≤ ∑ _a : A, ∑ _p : S, Real.log (2 * (X : ℝ)) := by
        apply Finset.sum_le_sum
        intro a _
        apply Finset.sum_le_sum
        intro p _
        simpa only [T, Nat.cast_mul, Nat.cast_ofNat] using
          Valuation.kernel_diag_le (hS p p.property) (by omega : 2 * X ≠ 0) (a : ℕ)
      _ = _ := by simp [mul_assoc]
  have hcost (a b : A) : cost (a : ℕ) (b : ℕ) =
      ∑ p : S, max (-(T p a b)) 0 := by
    have hbound : (a : ℕ) + (b : ℕ) ≤ 2 * X := by
      have := hX a a.property
      have := hX b b.property
      omega
    change cost (a : ℕ) (b : ℕ) =
      ∑ p : S, max (-(Valuation.kernel p (Nat.log p (2 * X)) a b)) 0
    rw [Finset.sum_coe_sort S
      (fun p => max (-(Valuation.kernel p (Nat.log p (2 * X)) a b)) 0)]
    exact Valuation.cost_eq_sum_kernel_negPart S hS
      (hpos a a.property) (hpos b b.property)
      (hsup a a.property b b.property) hbound
  have hcostsum : (∑ a ∈ A, ∑ b ∈ A, cost a b) =
      ∑ p : S, ∑ a : A, ∑ b : A, max (-(T p a b)) 0 := by
    calc
      _ = ∑ a : A, ∑ b : A, cost (a : ℕ) (b : ℕ) := by
        symm
        calc
          _ = ∑ a : A, ∑ b ∈ A, cost (a : ℕ) b := by
            apply Finset.sum_congr rfl
            intro a _
            exact Finset.sum_coe_sort A (fun b => cost (a : ℕ) b)
          _ = _ := Finset.sum_coe_sort A (fun a => ∑ b ∈ A, cost a b)
      _ = ∑ a : A, ∑ b : A, ∑ p : S, max (-(T p a b)) 0 := by
        simp_rw [hcost]
      _ = ∑ a : A, ∑ p : S, ∑ b : A, max (-(T p a b)) 0 := by
        apply Finset.sum_congr rfl
        intro a _
        exact Finset.sum_comm
      _ = _ := Finset.sum_comm
  rw [hcostsum]
  calc
    _ ≤ (S.card : ℝ) * (∑ a : A, ∑ p : S, T p a a) := by
      simpa only [Fintype.card_coe] using henergy
    _ ≤ (S.card : ℝ) *
        ((A.card : ℝ) * (S.card : ℝ) * Real.log (2 * (X : ℝ))) :=
      mul_le_mul_of_nonneg_left htrace (Nat.cast_nonneg _)
    _ = _ := by ring

end SumSupport
