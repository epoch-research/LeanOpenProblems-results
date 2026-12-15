import Submission.Flag7SparseBlocks

set_option Elab.async false

/-!
# Exact expanded flag matrices

Precomputed integer products are useful only after Lean verifies them. These
lemmas connect such integer products to the rational matrices used by the SOS
kernel; no generated arithmetic table is trusted.
-/
namespace FiniteFlagAlgebra.Flag7Effective

open Finset Matrix FiniteFlagAlgebra.Flag7PSD FiniteFlagAlgebra.Flag7Sparse
open scoped BigOperators Matrix

variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq B]

/-- Integer congruence commutes with the embedding into the rationals, also
for a rectangular change of basis. -/
theorem rectangular_congruence_cast (N : Matrix A B ℤ) (Q : Matrix B B ℤ) :
    (N * Q * Nᵀ).map (fun z : ℤ => (z : ℚ)) =
      N.map (fun z : ℤ => (z : ℚ)) * asRat Q *
        (N.map (fun z : ℤ => (z : ℚ)))ᵀ := by
  let f : ℤ →+* ℚ := Int.castRingHom ℚ
  change (N * Q * Nᵀ).map f = N.map f * Q.map f * (N.map f)ᵀ
  rw [Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map]

/-- An exactly verified integer product yields an exact rational flag matrix. -/
theorem expanded_matrix (N : Matrix A B ℤ) (Q : Matrix B B ℤ) (W : Matrix A A ℤ)
    (basis : Matrix A B ℚ) (den : ℚ)
    (hN : basis = N.map (fun z : ℤ => (z : ℚ))) (hW : N * Q * Nᵀ = W) :
    (fun i j => (basis * asRat Q * basisᵀ) i j / den) =
      (fun i j => ((W i j : ℤ) : ℚ) / den) := by
  have h : basis * asRat Q * basisᵀ = W.map (fun z : ℤ => (z : ℚ)) := by
    rw [hN, ← rectangular_congruence_cast, hW]
  funext i j
  rw [h]
  rfl

/-- Selecting an integer matrix entry and casting is the same as selecting
from the rational matrix obtained by casting entrywise and dividing. -/
theorem optionEntry_cast_div {α : Type*} (W : α → α → ℤ) (den : ℚ)
    (a b : Option α) :
    optionEntry (fun i j => ((W i j : ℤ) : ℚ) / den) a b =
      ((optionEntry W a b : ℤ) : ℚ) / den := by
  cases a <;> cases b <;> simp [optionEntry]

end FiniteFlagAlgebra.Flag7Effective
