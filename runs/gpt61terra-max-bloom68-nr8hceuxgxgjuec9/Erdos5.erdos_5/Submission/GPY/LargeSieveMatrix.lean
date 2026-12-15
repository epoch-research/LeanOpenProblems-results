import Submission.GPY.GramBessel

/-!
# The matrix form of the dual large-sieve inequality

For any finite complex matrix, a bound on the absolute row sums of its Gram
matrix bounds the sum of the squared moduli of the matrix–vector products.
This is the Hilbert-space step in the large sieve, without any assertion
about separated exponential frequencies or prime distribution.
-/

open Finset
open scoped BigOperators InnerProductSpace

namespace GPY.LargeSieveMatrix

open GPY.GramBessel

/-- The finite matrix form of the Gram/Bessel inequality. -/
theorem matrix_bessel {ι ν : Type*} [Fintype ν] (s : Finset ι)
    (A : ι → ν → ℂ) (a : ν → ℂ) (B : ℝ) (hB : 0 ≤ B)
    (hrow : ∀ i ∈ s, (∑ j ∈ s,
      ‖∑ n : ν, A i n * (starRingEnd ℂ) (A j n)‖) ≤ B) :
    (∑ i ∈ s, ‖∑ n : ν, A i n * a n‖ ^ 2) ≤
      B * (∑ n : ν, ‖a n‖ ^ 2) := by
  classical
  let v : ι → EuclideanSpace ℂ ν := fun i => WithLp.toLp 2 (fun n => (starRingEnd ℂ) (A i n))
  let x : EuclideanSpace ℂ ν := WithLp.toLp 2 a
  have hvx : ∀ i, ⟪v i, x⟫_ℂ = ∑ n : ν, A i n * a n := by
    intro i
    rw [PiLp.inner_apply]
    apply Finset.sum_congr rfl
    intro n hn
    change ⟪(starRingEnd ℂ) (A i n), a n⟫_ℂ = A i n * a n
    rw [RCLike.inner_apply', Complex.conj_conj]
  have hvv : ∀ i j, ⟪v i, v j⟫_ℂ =
      ∑ n : ν, A i n * (starRingEnd ℂ) (A j n) := by
    intro i j
    rw [PiLp.inner_apply]
    apply Finset.sum_congr rfl
    intro n hn
    change ⟪(starRingEnd ℂ) (A i n), (starRingEnd ℂ) (A j n)⟫_ℂ = _
    rw [RCLike.inner_apply', Complex.conj_conj]
  have hx : ‖x‖ ^ 2 = ∑ n : ν, ‖a n‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
  have hr : ∀ i ∈ s, (∑ j ∈ s, ‖⟪v i, v j⟫_ℂ‖) ≤ B := by
    intro i hi
    simpa only [hvv] using hrow i hi
  have hb := sum_inner_sq_le_of_gram_row_bound s v x B hB hr
  simpa only [hvx, hx] using hb

#print axioms matrix_bessel

end GPY.LargeSieveMatrix
