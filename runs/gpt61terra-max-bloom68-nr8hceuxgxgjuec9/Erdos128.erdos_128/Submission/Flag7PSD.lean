import Submission.FlagAlgebra

set_option Elab.async false

/-!
# Exact integer congruences and real PSD transport

The 17 stored matrices have integer numerators and integer congruence witnesses.
This module reduces their exact checks to integer arithmetic and proves that
rational PSD implies real PSD for finite matrices, by continuity and rational
density. No numerical matrix solver or compiled-code oracle is used.
-/

namespace FiniteFlagAlgebra.Flag7PSD

open Finset Matrix
open scoped Matrix BigOperators

variable {A : Type*} [Fintype A] [DecidableEq A]

/-- Interpret an integer matrix over the rationals. -/
def asRat (M : Matrix A A ℤ) : Matrix A A ℚ := M.map (fun z => (z : ℚ))

/-- Exact commutation of congruence and the integer-to-rational embedding. -/
theorem congruence_cast (Q R : Matrix A A ℤ) :
    asRat (R * Q * Rᵀ) = asRat R * asRat Q * (asRat R)ᵀ := by
  simp only [asRat, Matrix.map_mul_intCast, Matrix.transpose_map]

/-- A symmetric numerator gives a symmetric congruence without computing all
entries twice. -/
theorem congruence_symmetric (Q R : Matrix A A ℤ)
    (hq : ∀ i j, Q i j = Q j i) :
    ∀ i j, (R * Q * Rᵀ) i j = (R * Q * Rᵀ) j i := by
  have ht : Qᵀ = Q := by
    ext i j
    exact hq j i
  have hsym : (R * Q * Rᵀ)ᵀ = R * Q * Rᵀ := by
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, ht, Matrix.mul_assoc]
  intro i j
  exact (congrFun (congrFun hsym i) j).symm

/-- Integer strict row-dominance is an exact witness for the rational matrix. -/
theorem rational_psd_of_integer_congruence (Q R : Matrix A A ℤ)
    (hq : ∀ i j, Q i j = Q j i)
    (hdom : ∀ i, (∑ j ∈ Finset.univ.erase i, |(R * Q * Rᵀ) i j|) <
      (R * Q * Rᵀ) i i) :
    ∀ x : A → ℚ, 0 ≤ quadratic (asRat Q) x := by
  apply quadratic_nonneg_of_strict_congruence (asRat Q) (asRat R)
  · intro i j
    rw [← congruence_cast]
    change ((R * Q * Rᵀ) i j : ℚ) = ((R * Q * Rᵀ) j i : ℚ)
    exact_mod_cast congruence_symmetric Q R hq i j
  · intro i
    rw [← congruence_cast]
    change (∑ j ∈ Finset.univ.erase i, |((R * Q * Rᵀ) i j : ℚ)|) <
      ((R * Q * Rᵀ) i i : ℚ)
    exact_mod_cast hdom i

/-- Rational finite quadratic forms commute with casting to the reals. -/
theorem quadratic_cast_real (Q : Matrix A A ℚ) (x : A → ℚ) :
    quadratic (fun i j => (Q i j : ℝ)) (fun i => (x i : ℝ)) =
      ((quadratic Q x : ℚ) : ℝ) := by
  simp only [quadratic, Rat.cast_sum, Rat.cast_mul]

/-- A rational PSD certificate proves PSD for *all real vectors*: the real
quadratic is continuous and rational vectors are dense. -/
theorem real_quadratic_nonneg_of_rational (Q : Matrix A A ℚ)
    (hQ : ∀ x : A → ℚ, 0 ≤ quadratic Q x) :
    ∀ x : A → ℝ, 0 ≤ quadratic (fun i j => (Q i j : ℝ)) x := by
  let f : (A → ℝ) → ℝ := fun x => quadratic (fun i j => (Q i j : ℝ)) x
  have hcont : Continuous f := by
    dsimp [f, quadratic]
    fun_prop
  have hclosed : IsClosed {x : A → ℝ | 0 ≤ f x} := isClosed_le continuous_const hcont
  have hdense : DenseRange (fun x : A → ℚ => fun i => (x i : ℝ)) := by
    exact DenseRange.piMap (fun _ : A => Rat.denseRange_cast)
  intro x
  change 0 ≤ f x
  refine hdense.induction_on (p := fun z => 0 ≤ f z) x hclosed ?_
  intro y
  change 0 ≤ quadratic (fun i j => (Q i j : ℝ)) (fun i => (y i : ℝ))
  rw [quadratic_cast_real]
  exact_mod_cast hQ y

/-- The exact rectangular change of basis and positive denominator preserve
PSD; `N` need not be square or have full rank. -/
theorem rational_basis_nonneg {B : Type*} [Fintype B] [DecidableEq B]
    (N : Matrix A B ℚ) (Q R : Matrix B B ℤ) (den : ℚ) (hden : 0 < den)
    (hq : ∀ i j, Q i j = Q j i)
    (hdom : ∀ i, (∑ j ∈ Finset.univ.erase i, |(R * Q * Rᵀ) i j|) <
      (R * Q * Rᵀ) i i) :
    ∀ x : A → ℚ, 0 ≤ quadratic (fun i j => (N * asRat Q * Nᵀ) i j / den) x := by
  have hqs : ∀ i j, asRat Q i j = asRat Q j i := by
    intro i j
    change (Q i j : ℚ) = (Q j i : ℚ)
    rw [hq i j]
  have hqpsd := matrix_psd_of_quadratic_nonneg (asRat Q) hqs
    (rational_psd_of_integer_congruence Q R hq hdom)
  have hnpsd := hqpsd.mul_mul_conjTranspose_same N
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hnpsd
  exact quadratic_div_nonneg (N * asRat Q * Nᵀ) den hden
    (quadratic_nonneg_of_matrix_psd _ hnpsd)

/-- The same exact integer certificate controls every real vector. -/
theorem real_basis_nonneg {B : Type*} [Fintype B] [DecidableEq B]
    (N : Matrix A B ℚ) (Q R : Matrix B B ℤ) (den : ℚ) (hden : 0 < den)
    (hq : ∀ i j, Q i j = Q j i)
    (hdom : ∀ i, (∑ j ∈ Finset.univ.erase i, |(R * Q * Rᵀ) i j|) <
      (R * Q * Rᵀ) i i) :
    ∀ x : A → ℝ, 0 ≤ quadratic (fun i j =>
      (((N * asRat Q * Nᵀ) i j / den : ℚ) : ℝ)) x :=
  real_quadratic_nonneg_of_rational _ (rational_basis_nonneg N Q R den hden hq hdom)

end FiniteFlagAlgebra.Flag7PSD
