import Mathlib

/-!
# A finite Gram-matrix form of Bessel's inequality

The large sieve begins with an estimate for a finite family of vectors whose
Gram matrix has bounded absolute row sums.  This file proves that estimate
without any separation or number-theoretic hypotheses.  In particular, it is
not a statement of Bombieri–Vinogradov or the prime number theorem.
-/

open Finset
open scoped BigOperators InnerProductSpace

namespace GPY.GramBessel

/-- A nonnegative symmetric kernel with row sums at most `B` has quadratic
form at most `B` times the square norm.  No sign condition is needed on `u`. -/
theorem symmetric_kernel_quadratic_le {ι : Type*} (s : Finset ι)
    (K : ι → ι → ℝ) (u : ι → ℝ) (B : ℝ)
    (hK : ∀ i ∈ s, ∀ j ∈ s, 0 ≤ K i j)
    (hsym : ∀ i ∈ s, ∀ j ∈ s, K i j = K j i)
    (hrow : ∀ i ∈ s, (∑ j ∈ s, K i j) ≤ B) :
    (∑ i ∈ s, ∑ j ∈ s, u i * u j * K i j) ≤
      B * (∑ i ∈ s, u i ^ 2) := by
  have hswap : (∑ i ∈ s, ∑ j ∈ s, u j ^ 2 * K i j) =
      ∑ i ∈ s, ∑ j ∈ s, u i ^ 2 * K i j := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    rw [hsym j hj i hi]
  have hdiag : (∑ i ∈ s, ∑ j ∈ s, u i ^ 2 * K i j) =
      ∑ i ∈ s, u i ^ 2 * (∑ j ∈ s, K i j) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mul_sum]
  calc
    _ ≤ ∑ i ∈ s, ∑ j ∈ s, ((u i ^ 2 + u j ^ 2) / 2) * K i j := by
      apply Finset.sum_le_sum
      intro i hi
      apply Finset.sum_le_sum
      intro j hj
      apply mul_le_mul_of_nonneg_right _ (hK i hi j hj)
      nlinarith [sq_nonneg (u i - u j)]
    _ = ∑ i ∈ s, ∑ j ∈ s, (u i ^ 2 * K i j + u j ^ 2 * K i j) / 2 := by
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      ring
    _ = ((∑ i ∈ s, ∑ j ∈ s, u i ^ 2 * K i j) +
        (∑ i ∈ s, ∑ j ∈ s, u j ^ 2 * K i j)) / 2 := by
      simp only [← Finset.sum_div, Finset.sum_add_distrib]
    _ = ∑ i ∈ s, u i ^ 2 * (∑ j ∈ s, K i j) := by rw [hswap, hdiag]; ring
    _ ≤ ∑ i ∈ s, u i ^ 2 * B := by
      apply Finset.sum_le_sum
      intro i hi
      exact mul_le_mul_of_nonneg_left (hrow i hi) (sq_nonneg _)
    _ = B * (∑ i ∈ s, u i ^ 2) := by rw [← Finset.sum_mul, mul_comm]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Bessel's inequality for a family whose Gram matrix has bounded absolute
row sums.  This form permits an arbitrary finite index set and a nonorthogonal
family; orthogonality is not assumed. -/
theorem sum_inner_sq_le_of_gram_row_bound {ι : Type*} (s : Finset ι)
    (v : ι → E) (x : E) (B : ℝ) (hB : 0 ≤ B)
    (hrow : ∀ i ∈ s, (∑ j ∈ s, ‖⟪v i, v j⟫_ℂ‖) ≤ B) :
    (∑ i ∈ s, ‖⟪v i, x⟫_ℂ‖ ^ 2) ≤ B * ‖x‖ ^ 2 := by
  classical
  let c : ι → ℂ := fun i => ⟪v i, x⟫_ℂ
  let y : E := ∑ i ∈ s, c i • v i
  let S : ℝ := ∑ i ∈ s, ‖c i‖ ^ 2
  have hS : 0 ≤ S := Finset.sum_nonneg (fun i hi => sq_nonneg _)
  have hinner : ⟪y, x⟫_ℂ = (S : ℂ) := by
    dsimp [y, S]
    rw [sum_inner, Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [inner_smul_left]
    change (starRingEnd ℂ) (c i) * c i = (‖c i‖ ^ 2 : ℝ)
    rw [← Complex.normSq_eq_norm_sq]
    exact Complex.normSq_eq_conj_mul_self.symm
  have hSle : S ≤ ‖y‖ * ‖x‖ := by
    have hc := norm_inner_le_norm y x (𝕜 := ℂ)
    rw [hinner, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hS] at hc
    exact hc
  have hnorm : ‖y‖ ^ 2 ≤
      ∑ i ∈ s, ∑ j ∈ s, ‖c i‖ * ‖c j‖ * ‖⟪v i, v j⟫_ℂ‖ := by
    have hself : ‖y‖ ^ 2 = ‖⟪y, y⟫_ℂ‖ := by
      have h := InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) y
      change ‖y‖ ^ 2 = Complex.re ⟪y, y⟫_ℂ at h
      have h' := Complex.re_le_norm ⟪y, y⟫_ℂ
      have hone := norm_inner_le_norm y y (𝕜 := ℂ)
      nlinarith
    rw [hself]
    dsimp only [y]
    rw [sum_inner]
    calc
      _ ≤ ∑ i ∈ s, ‖⟪c i • v i, ∑ j ∈ s, c j • v j⟫_ℂ‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ s, ∑ j ∈ s, ‖c i‖ * ‖c j‖ * ‖⟪v i, v j⟫_ℂ‖ := by
        apply Finset.sum_le_sum
        intro i hi
        rw [inner_sum]
        calc
          _ ≤ ∑ j ∈ s, ‖⟪c i • v i, c j • v j⟫_ℂ‖ := norm_sum_le _ _
          _ = ∑ j ∈ s, ‖c i‖ * ‖c j‖ * ‖⟪v i, v j⟫_ℂ‖ := by
            apply Finset.sum_congr rfl
            intro j hj
            rw [inner_smul_left, inner_smul_right, norm_mul, norm_mul, Complex.norm_conj, mul_assoc]
  have hgram : (∑ i ∈ s, ∑ j ∈ s, ‖c i‖ * ‖c j‖ * ‖⟪v i, v j⟫_ℂ‖) ≤ B * S := by
    apply symmetric_kernel_quadratic_le s _ _ B
    · intro i hi j hj
      exact norm_nonneg _
    · intro i hi j hj
      rw [← inner_conj_symm (v i) (v j), Complex.norm_conj]
    · exact hrow
  have hnorm' : ‖y‖ ^ 2 ≤ B * S := hnorm.trans hgram
  by_cases hS0 : S = 0
  · simpa [S, c, hS0] using mul_nonneg hB (sq_nonneg ‖x‖)
  · have hSpos : 0 < S := lt_of_le_of_ne hS (Ne.symm hS0)
    have hsquare : S ^ 2 ≤ (‖y‖ * ‖x‖) ^ 2 :=
      (sq_le_sq₀ hS (mul_nonneg (norm_nonneg _) (norm_nonneg _))).2 hSle
    have hprod : S * S ≤ (B * ‖x‖ ^ 2) * S := by
      nlinarith [mul_le_mul_of_nonneg_right hnorm' (sq_nonneg ‖x‖)]
    have hfinal : S ≤ B * ‖x‖ ^ 2 := le_of_mul_le_mul_right hprod hSpos
    simpa [S, c] using hfinal

#print axioms symmetric_kernel_quadratic_le
#print axioms sum_inner_sq_le_of_gram_row_bound

end GPY.GramBessel
