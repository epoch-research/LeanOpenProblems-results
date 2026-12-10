import Submission.Framework

namespace HeightConstruction

/-- Forget the sum coordinate, keeping the first coordinates fixed. -/
def undoSum {m : ℕ} (x : Fin (m+1) → ℤ) : Fin (m+1) → ℤ :=
  Fin.snoc (fun i => x i.castSucc) (x (Fin.last m) - ∑ i : Fin m, x i.castSucc)

def homogenize {m : ℕ} (x : Fin m → ℤ) : Fin (m+1) → ℤ :=
  Fin.snoc x (-(∑ i : Fin m, x i))

/-- The integral columns after a fixed perturbation of the dilated homogeneous basis. -/
def pert {m : ℕ} (C : IMat m) (T : ℤ) : Matrix (Fin (m+1)) (Fin m) ℤ := fun i j =>
  T * homogenize (fun k => C k j) i +
    undoSum (fun k => if k = j.succ then 1 else 0) i

/-- Append the columns of `pert` after a first column `x`. -/
def prependCol {m : ℕ} (x : Fin (m+1) → ℤ) (A : Matrix (Fin (m+1)) (Fin m) ℤ) : IMat (m+1) :=
  fun i => Fin.cons (x i) (A i)

def normal {m : ℕ} (C : IMat m) (T : ℤ) (i : Fin (m+1)) : ℤ :=
  (prependCol (fun k => if k = i then 1 else 0) (pert C T)).det

end HeightConstruction
