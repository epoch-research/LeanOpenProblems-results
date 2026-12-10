import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! # Filtered divided differences and coefficient slices of a polynomial determinant -/
namespace Audit104.SeedSeparator
noncomputable section
open MvPolynomial
open scoped Classical

/-- With `y` in the coefficient algebra, a row of the difference matrix has
`X`-degree at most `deg p - 1`. The other grading need not be bounded. -/
theorem divided_difference {L R σ : Type*} [Field L] [CommRing R] [Fintype σ]
    (g : L →+* R) (y : σ → R) (p : MvPolynomial σ L) :
    ∃ M : σ → MvPolynomial σ R, (∀ j, (M j).totalDegree ≤ p.totalDegree - 1) ∧
      C (eval₂Hom g y p) - map g p = ∑ j, M j * (C (y j) - X j) := by
  let Good (f : MvPolynomial σ L) := ∃ M : σ → MvPolynomial σ R,
    (∀ j, (M j).totalDegree ≤ f.totalDegree - 1) ∧
      C (eval₂Hom g y f) - map g f = ∑ j, M j * (C (y j) - X j)
  have hC (a : L) : Good (C a) := ⟨fun _ ↦ 0, by simp, by simp⟩
  have hmul (f : MvPolynomial σ L) (i : σ) (h : Good f) : Good (f * X i) := by
    rcases eq_or_ne f 0 with rfl | hf
    · simpa using h
    obtain ⟨M, hdeg, he⟩ := h
    refine ⟨fun j ↦ C (y i) * M j + if j = i then map g f else 0, fun j ↦ ?_, ?_⟩
    · rw [totalDegree_mul_of_isDomain hf (X_ne_zero i), totalDegree_X]
      simp only [Nat.add_sub_cancel]
      apply (totalDegree_add ..).trans (max_le _ _)
      · exact (totalDegree_mul ..).trans (by simpa using (hdeg j).trans (Nat.sub_le ..))
      · split
        · exact Finset.sup_mono (support_map_subset g f)
        · simp
    · simp only [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum,
        ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, ← he,
        map_mul, eval₂Hom_X', map_X]
      ring
  have hm := @MvPolynomial.induction_on_monomial L σ _ Good hC hmul
  choose M hdeg he using hm
  refine ⟨fun j ↦ ∑ e ∈ p.support, M e (coeff e p) j, fun j ↦ ?_, ?_⟩
  · apply totalDegree_finsetSum_le
    intro e h
    exact (hdeg ..).trans (Nat.sub_le_sub_right ((totalDegree_monomial_le ..).trans (le_totalDegree h)) 1)
  · conv_lhs => rw [p.as_sum]
    simp only [map_sum, ← Finset.sum_sub_distrib, he, Finset.sum_mul]
    exact Finset.sum_comm

/-- Uniform entry bound, with no hypothesis on the coefficient ring. -/
theorem degree_det_le {R σ ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι (MvPolynomial σ R)) {d : ℕ} (hd : ∀ i j, (A i j).totalDegree ≤ d) :
    A.det.totalDegree ≤ Fintype.card ι * d := by
  rw [Matrix.det_apply]; apply totalDegree_finsetSum_le
  intro π _
  have hp := (totalDegree_finsetProd Finset.univ (fun i ↦ A (π i) i)).trans
    (Finset.sum_le_sum (fun i _ ↦ hd (π i) i))
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simpa [h] using hp

/-- Apply a `Y`-coefficient functional coefficientwise in the outer `X` variables. -/
def sliceCoeff {σ τ L : Type*} [CommRing L] (m : τ →₀ ℕ)
    (p : MvPolynomial σ (MvPolynomial τ L)) : MvPolynomial σ L :=
  ∑ e ∈ p.support, monomial e (coeff m (coeff e p))

theorem degree_sliceCoeff_le {σ τ L : Type*} [CommRing L] (m : τ →₀ ℕ)
    (p : MvPolynomial σ (MvPolynomial τ L)) : (sliceCoeff m p).totalDegree ≤ p.totalDegree :=
  totalDegree_finsetSum_le (fun _ he ↦ (totalDegree_monomial_le ..).trans (le_totalDegree he))

theorem eval_sliceCoeff {σ τ L : Type*} [Fintype σ] [CommRing L] (m : τ →₀ ℕ)
    (p : MvPolynomial σ (MvPolynomial τ L)) (w : σ → L) :
    eval w (sliceCoeff m p) = coeff m (eval (C ∘ w) p) := by
  rw [sliceCoeff, map_sum, eval_eq' (C ∘ w), coeff_sum]
  apply Finset.sum_congr rfl; intro e _
  simp only [eval_monomial, Finsupp.prod_pow, Function.comp_apply, ← map_pow, ← map_prod]
  rw [mul_comm (coeff e p), coeff_C_mul, mul_comm]

end
end Audit104.SeedSeparator
