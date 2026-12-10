import Submission.Core

/-! # Rectangular matrices and their normal vectors -/

namespace E1

open Matrix
open scoped BigOperators Matrix

/-- Join one column on the left of a rectangular matrix. -/
def aug {R : Type*} {d : ℕ} (v : Fin (d+1) → R) (T : Matrix (Fin (d+1)) (Fin d) R) :
    Matrix (Fin (d+1)) (Fin (d+1)) R :=
  Matrix.of fun i => Fin.cons (v i) (T i)

/-- The linear functional given by taking determinant after joining a column. -/
noncomputable def normal {R : Type*} [CommRing R] {d : ℕ}
    (T : Matrix (Fin (d+1)) (Fin d) R) (i : Fin (d+1)) : R :=
  (aug (Pi.single i 1) T).det

end E1
