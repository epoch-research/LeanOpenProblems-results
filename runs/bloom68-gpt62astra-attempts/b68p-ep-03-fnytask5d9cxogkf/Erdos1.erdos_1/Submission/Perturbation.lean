import Submission.Decoder
import Submission.Packing

namespace DSS

open Matrix

/-- Perturbation parameter for a dyadic digit radix `2^k`. -/
def factor (h c k : ℕ) : ℤ := ↑(2^k / h + c : ℕ)

/-- The cofactor obtained by appending the `i`th coordinate vector. -/
def minorWeight {n : ℕ} (V : Matrix (Fin (n+1)) (Fin (n+1)) ℤ)
    (H : Matrix (Fin (n+1)) (Fin n) ℤ) (t : ℤ) (i : Fin (n+1)) : ℤ :=
  (Matrix.of (fun r j : Fin (n+1) => Fin.lastCases (if r = i then 1 else 0)
    (fun l : Fin n => (V * pert H t) r l) j)).det

end DSS
