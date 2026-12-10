import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic

/-!
# Explicit Euclidean Loewner order for finite real matrices

No order instance on matrices is opened here: `Loewner A B` means that
`B - A` is positive semidefinite, never entrywise comparison. Empty index
types are allowed throughout.
-/

set_option linter.unusedSectionVars false

open scoped BigOperators
open Matrix

noncomputable section

namespace StarWindowMatrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Euclidean Loewner comparison, explicitly distinguished from entrywise order. -/
def Loewner (A B : Matrix ι ι ℝ) : Prop := (B - A).PosSemidef

lemma loewner_refl (A : Matrix ι ι ℝ) : Loewner A A := by
  simp [Loewner, Matrix.PosSemidef.zero]

lemma loewner_trans {A B C : Matrix ι ι ℝ} (hAB : Loewner A B)
    (hBC : Loewner B C) : Loewner A C := by
  simpa [Loewner, sub_add_sub_cancel] using hBC.add hAB

lemma loewner_add {A B C D : Matrix ι ι ℝ} (hAB : Loewner A B)
    (hCD : Loewner C D) : Loewner (A + C) (B + D) := by
  simpa only [Loewner, add_sub_add_comm] using hAB.add hCD

lemma loewner_smul {A B : Matrix ι ι ℝ} (hAB : Loewner A B)
    {c : ℝ} (hc : 0 ≤ c) : Loewner (c • A) (c • B) := by
  simpa only [Loewner, smul_sub] using hAB.smul hc

lemma loewner_zero_iff (A : Matrix ι ι ℝ) : Loewner 0 A ↔ A.PosSemidef := by
  simp [Loewner]

lemma loewner_iff_quadratic {A B : Matrix ι ι ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    Loewner A B ↔ ∀ x : ι → ℝ, x ⬝ᵥ (A *ᵥ x) ≤ x ⬝ᵥ (B *ᵥ x) := by
  rw [Loewner, Matrix.posSemidef_iff_dotProduct_mulVec]
  simp only [hB.sub hA, true_and, star_trivial, Matrix.sub_mulVec,
    dotProduct_sub, sub_nonneg]

lemma loewner_trace {A B : Matrix ι ι ℝ} (h : Loewner A B) : A.trace ≤ B.trace := by
  have ht := h.trace_nonneg
  rw [Matrix.trace_sub] at ht
  linarith

lemma loewner_conjugate {A B : Matrix ι ι ℝ} (h : Loewner A B)
    (C : Matrix ι ι ℝ) : Loewner (Cᵀ * A * C) (Cᵀ * B * C) := by
  have hp := h.conjTranspose_mul_mul_same C
  simpa only [Loewner, Matrix.conjTranspose_eq_transpose_of_trivial,
    mul_sub, sub_mul] using hp

lemma loewner_conjugate_right {A B : Matrix ι ι ℝ} (h : Loewner A B)
    (C : Matrix ι ι ℝ) : Loewner (C * A * Cᵀ) (C * B * Cᵀ) := by
  simpa using loewner_conjugate h Cᵀ

lemma hermitian_transpose {A : Matrix ι ι ℝ} (h : A.IsHermitian) : Aᵀ = A := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using h.eq

lemma square_posSemidef {A : Matrix ι ι ℝ} (h : A.IsHermitian) : (A ^ 2).PosSemidef := by
  simpa only [pow_two, h.eq] using Matrix.posSemidef_conjTranspose_mul_self A

lemma trace_even_nonneg {A : Matrix ι ι ℝ} (h : A.IsHermitian) (k : ℕ) :
    0 ≤ (A ^ (2 * k)).trace := by
  rw [mul_comm 2 k, pow_mul]
  exact (square_posSemidef (h.pow k)).trace_nonneg

lemma trace_conj (U : Matrix.unitaryGroup ι ℝ) (A : Matrix ι ι ℝ) :
    (Unitary.conjStarAlgAut ℝ _ U A).trace = A.trace := by
  simp [Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle]

lemma posSemidef_conj_iff (U : Matrix.unitaryGroup ι ℝ) (A : Matrix ι ι ℝ) :
    (Unitary.conjStarAlgAut ℝ _ U A).PosSemidef ↔ A.PosSemidef := by
  simpa only [Unitary.conjStarAlgAut_apply] using
    (Unitary.isUnit_coe (U := U)).posSemidef_star_right_conjugate_iff (x := A)

lemma loewner_conj_iff (U : Matrix.unitaryGroup ι ℝ) (A B : Matrix ι ι ℝ) :
    Loewner (Unitary.conjStarAlgAut ℝ _ U A) (Unitary.conjStarAlgAut ℝ _ U B) ↔
      Loewner A B := by
  simp only [Loewner, ← map_sub, posSemidef_conj_iff]

lemma diagonalization_eq {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    Unitary.conjStarAlgAut ℝ _ (star hA.eigenvectorUnitary) A =
      Matrix.diagonal hA.eigenvalues := by
  simpa using hA.conjStarAlgAut_star_eigenvectorUnitary

lemma loewner_scalar_iff_eigenvalues {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (r : ℝ) :
    Loewner A (r • 1) ↔ ∀ i, hA.eigenvalues i ≤ r := by
  rw [← loewner_conj_iff (star hA.eigenvectorUnitary) A (r • 1)]
  simp only [map_smul, map_one, diagonalization_eq hA, Loewner]
  rw [← Matrix.diagonal_one, ← Matrix.diagonal_smul, Matrix.diagonal_sub]
  simp [Matrix.posSemidef_diagonal_iff, sub_nonneg]

lemma scalar_loewner_iff_eigenvalues {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (r : ℝ) :
    Loewner (r • 1) A ↔ ∀ i, r ≤ hA.eigenvalues i := by
  rw [← loewner_conj_iff (star hA.eigenvectorUnitary) (r • 1) A]
  simp only [map_smul, map_one, diagonalization_eq hA, Loewner]
  rw [← Matrix.diagonal_one, ← Matrix.diagonal_smul, Matrix.diagonal_sub]
  simp [Matrix.posSemidef_diagonal_iff, sub_nonneg]

/-- A symmetric matrix in `[-R I,R I]` has square bounded by `R² I`.
This does not divide by `R`, and thus includes `R = 0`. -/
theorem square_le_of_bounds {Y : Matrix ι ι ℝ} (hY : Y.IsHermitian) {R : ℝ}
    (hl : Loewner ((-R) • 1) Y) (hu : Loewner Y (R • 1)) :
    Loewner (Y ^ 2) (R ^ 2 • 1) := by
  have hl' := (scalar_loewner_iff_eigenvalues hY (-R)).mp hl
  have hu' := (loewner_scalar_iff_eigenvalues hY R).mp hu
  rw [← loewner_conj_iff (star hY.eigenvectorUnitary) (Y ^ 2) (R ^ 2 • 1)]
  simp only [map_pow, map_smul, map_one, diagonalization_eq hY, Loewner]
  rw [← Matrix.diagonal_one, ← Matrix.diagonal_smul, Matrix.diagonal_pow,
    Matrix.diagonal_sub, Matrix.posSemidef_diagonal_iff]
  intro i
  simp only [Pi.smul_apply, Pi.pow_apply, smul_eq_mul, mul_one]
  nlinarith [hl' i, hu' i, mul_nonneg (sub_nonneg.mpr (hu' i))
    (show 0 ≤ R + hY.eigenvalues i by linarith [hl' i])]

/-- Trace of a fixed polynomial power in a symmetric matrix. -/
lemma trace_pow_eq_sum {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (k : ℕ) :
    (A ^ k).trace = ∑ i, hA.eigenvalues i ^ k := by
  rw [← trace_conj (star hA.eigenvectorUnitary) (A ^ k), map_pow,
    diagonalization_eq hA, Matrix.diagonal_pow, Matrix.trace_diagonal]
  simp only [Pi.pow_apply]

end StarWindowMatrix
