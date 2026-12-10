import FormalConjecturesUtil

/-! Common notation for the integer-matrix construction. -/
namespace ErdosFlow

open Matrix

/-- The square block obtained by deleting row zero. -/
def lowerBlock {n : ℕ} (C : Matrix (Fin (n + 1)) (Fin n) ℤ) :
    Matrix (Fin n) (Fin n) ℤ := C.submatrix Fin.succ id

/-- Integer separation at scale two. -/
def Separated {n : ℕ} (C : Matrix (Fin (n + 1)) (Fin n) ℤ) : Prop :=
  ∀ z : Fin n → ℤ, (∀ i, |(C.mulVec z) i| < 2) → z = 0

/-- The signed vector of maximal minors. -/
def normal {n : ℕ} (C : Matrix (Fin (n + 1)) (Fin n) ℤ) : Fin (n + 1) → ℤ :=
  fun i => (-1) ^ (i : ℕ) * (C.submatrix i.succAbove id).det

/-- The affine integer perturbation used for primitive approximation. -/
def perturb {n : ℕ} (C F : Matrix (Fin (n + 1)) (Fin n) ℤ) (t : ℤ) :
    Matrix (Fin (n + 1)) (Fin n) ℤ := t • C + F

end ErdosFlow
