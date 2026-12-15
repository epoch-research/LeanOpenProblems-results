import Mathlib

/-!
Finite correlation identities used in studying divisor-weighted slices.
The analytic estimates needed to apply these identities are not proved here.
In particular this file does not prove the Erdős 975 asymptotic.
-/

namespace Erdos975GramSeparation975

open scoped BigOperators

variable {ι κ : Type*}

/-- The finite (unnormalized) inner product. -/
def inner (t : Finset κ) (a b : κ → ℝ) : ℝ :=
  ∑ n ∈ t, a n * b n

/-- An inner product against an average of rows is the average of their
individual correlations. -/
theorem inner_sum_rows (t : Finset κ) (s : Finset ι)
    (a : κ → ℝ) (b : ι → κ → ℝ) :
    inner t a (fun n => ∑ i ∈ s, b i n) =
      ∑ i ∈ s, inner t a (b i) := by
  simp only [inner, Finset.mul_sum]
  exact Finset.sum_comm

/-- The signed difference has almost the full diagonal correlation when all
but one row have small correlation with the distinguished row.  No
probabilistic or number-theoretic input is hidden in this finite inequality. -/
theorem distinguished_row_correlation_bound [DecidableEq ι]
    (t : Finset κ) (s : Finset ι) (a : κ → ℝ) (b : ι → κ → ℝ)
    (i₀ : ι) (D E : ℝ) (hi₀ : i₀ ∈ s) (hE : 0 ≤ E)
    (hdiag : inner t a (b i₀) ≤ D)
    (hoff : ∀ i ∈ s, i ≠ i₀ → inner t a (b i) ≤ E) :
    inner t a (fun n => ∑ i ∈ s, b i n) ≤ D + (s.card : ℝ) * E := by
  rw [inner_sum_rows]
  have hs : (∑ i ∈ s, inner t a (b i)) =
      inner t a (b i₀) + ∑ i ∈ s.erase i₀, inner t a (b i) := by
    exact (Finset.add_sum_erase s (fun i => inner t a (b i)) hi₀).symm
  rw [hs]
  have he : (∑ i ∈ s.erase i₀, inner t a (b i)) ≤
      ∑ _i ∈ s.erase i₀, E := by
    apply Finset.sum_le_sum
    intro i hi
    have him := Finset.mem_erase.mp hi
    exact hoff i him.2 him.1
  have hcard : ((s.erase i₀).card : ℝ) ≤ (s.card : ℝ) := by
    exact_mod_cast (Finset.card_erase_le : (s.erase i₀).card ≤ s.card)
  simp only [Finset.sum_const, nsmul_eq_mul] at he
  nlinarith

/-- Pointwise-to-global square separation, valid for arbitrary real weights.
A proof of asymptotic orthogonality must additionally estimate the two square
sums; this theorem only carries out the finite algebra. -/
theorem square_difference_lower (t : Finset κ) (a b : κ → ℝ) :
    (∑ n ∈ t, (a n) ^ 2) ≤
      2 * (∑ n ∈ t, (a n - b n) ^ 2) + 2 * (∑ n ∈ t, (b n) ^ 2) := by
  have hp : ∀ n ∈ t, (a n) ^ 2 ≤ 2 * (a n - b n) ^ 2 + 2 * (b n) ^ 2 := by
    intro n hn
    nlinarith [sq_nonneg (a n - 2 * b n)]
  calc
    _ ≤ ∑ n ∈ t, (2 * (a n - b n) ^ 2 + 2 * (b n) ^ 2) :=
      Finset.sum_le_sum hp
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

#print axioms inner_sum_rows
#print axioms distinguished_row_correlation_bound
#print axioms square_difference_lower

end Erdos975GramSeparation975
