import Mathlib

/-! # Bounded total degree interpolation on affine point configurations

The separating coordinate can vary with the ordered pair of points. This
works over every field, with no hypothesis on the characteristic or size.
-/

namespace BC
open MvPolynomial Finset

/-- Affine linear polynomial taking the values `1, 0` at two different points. -/
theorem exists_separator {K σ : Type*} [Field K] {x y : σ → K} (h : x ≠ y) :
    ∃ P : MvPolynomial σ K, P.totalDegree ≤ 1 ∧ eval x P = 1 ∧ eval y P = 0 := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := Function.ne_iff.mp h
  refine ⟨(x i - y i)⁻¹ • (X i - C (y i)), ?_, ?_, ?_⟩
  · exact (totalDegree_smul_le ..).trans ((totalDegree_sub_C_le ..).trans (totalDegree_X _).le)
  · simp [smul_eq_C_mul, sub_ne_zero.mpr hi]
  · simp [smul_eq_C_mul]

/-- A cardinal polynomial at the `i`th node, of degree at most `#E-1`. -/
theorem exists_node_polynomial {K σ E : Type*} [Field K] [Fintype E]
    (x : E → σ → K) (hx : Function.Injective x) (i : E) :
    ∃ P : MvPolynomial σ K, P.totalDegree ≤ Fintype.card E - 1 ∧
      eval (x i) P = 1 ∧ ∀ j, j ≠ i → eval (x j) P = 0 := by
  classical
  let S := (univ : Finset E).erase i
  have hs : ∀ j : S, x i ≠ x j := fun j h ↦ (mem_erase.mp j.property).1 (hx h).symm
  choose p hpdeg hpi hpj using fun j : S ↦ exists_separator (hs j)
  refine ⟨∏ j, p j, ?_, by simp [hpi], ?_⟩
  · calc
      _ ≤ ∑ j : S, (p j).totalDegree := totalDegree_finsetProd ..
      _ ≤ ∑ _ : S, 1 := sum_le_sum fun j _ ↦ hpdeg j
      _ = _ := by simp [S]
  · intro j hji
    let k : S := ⟨j, mem_erase.mpr ⟨hji, mem_univ _⟩⟩
    rw [map_prod]
    exact prod_eq_zero (mem_univ k) (hpj k)

/-- Finite multivariate interpolation with a bound *independent of field size*. -/
theorem exists_interpolating {K σ E : Type*} [Field K] [Fintype E]
    (x : E → σ → K) (hx : Function.Injective x) (y : E → K) :
    ∃ P : MvPolynomial σ K, P.totalDegree ≤ Fintype.card E - 1 ∧ ∀ i, eval (x i) P = y i := by
  classical
  choose p hp hi hj using exists_node_polynomial x hx
  refine ⟨∑ i, y i • p i, totalDegree_finsetSum_le (fun i _ ↦ (totalDegree_smul_le ..).trans (hp i)), ?_⟩
  intro i
  rw [map_sum, sum_eq_single i]
  · simp [smul_eq_C_mul, hi]
  · intro j _ hji
    simp [smul_eq_C_mul, hj j i (Ne.symm hji)]
  · simp

end BC
