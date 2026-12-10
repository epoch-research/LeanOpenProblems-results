import Submission.SmallChart

/-! # Small lattices for the radix transfer -/

namespace Erdos1

open Matrix
open scoped BigOperators

/-- A cube-admissible rational lattice in the sum-zero hyperplane with a nonzero
chart determinant of absolute value less than the prescribed bound. -/
theorem small_lattice_for_transfer (e : ℚ) (he : 0 < e) :
    ∃ d : ℕ, ∃ F : Matrix (Fin (d + 1)) (Fin d) ℚ,
      (∀ x : Fin d → ℤ, (∀ i, |(F *ᵥ (fun j => (x j : ℚ))) i| < 1) → x = 0) ∧
      (∀ j, ∑ i, F i j = 0) ∧ (F.submatrix Fin.castSucc id).det ≠ 0 ∧
      |(F.submatrix Fin.castSucc id).det| < e :=
  small_chart he

end Erdos1
