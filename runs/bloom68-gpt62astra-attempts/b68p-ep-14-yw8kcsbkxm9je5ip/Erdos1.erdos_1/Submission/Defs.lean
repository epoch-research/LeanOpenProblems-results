import Mathlib

namespace E1Construction

open scoped BigOperators Matrix

/-- The doubled integer matrix in the sparse port construction. -/
def coupled {J : Type*} [DecidableEq J] {b : ℕ} [NeZero b]
    (G : Matrix J J ℤ) (r : J) : Matrix (ZMod b × J) (ZMod b × J) ℤ :=
  fun i k => (if i.1 = k.1 then G i.2 k.2 else 0) +
    (if i.2 = r ∧ k.1 = i.1 - 1 then 1 else 0)

/-- The matrix on sum-zero vectors, in coordinates omitting the last row. -/
def onDiff {d : ℕ} (G : Matrix (Fin (d+1)) (Fin (d+1)) ℤ) : Matrix (Fin d) (Fin d) ℤ :=
  fun i j => G i.castSucc j.castSucc - G i.castSucc (Fin.last d)

/-- Append the unique last entry making the sum zero. -/
def balance {d : ℕ} (v : Fin d → ℤ) : Fin (d+1) → ℤ := Fin.lastCases (-∑ i, v i) v

/-- Coordinates (the initial coordinates, the sum of all coordinates). -/
def toSum {d : ℕ} (x : Fin (d+1) → ℤ) : Fin (d+1) → ℤ :=
  Fin.lastCases (∑ i, x i) (fun i => x i.castSucc)

/-- Inverse change of coordinates to `toSum`. -/
def fromSum {d : ℕ} (y : Fin (d+1) → ℤ) : Fin (d+1) → ℤ :=
  Fin.lastCases (y (Fin.last d) - ∑ i : Fin d, y i.castSucc) (fun i => y i.castSucc)

/-- Shift the square matrix one column right, adding a final zero row. -/
def shifted {d : ℕ} (A : Matrix (Fin d) (Fin d) ℤ) : Matrix (Fin (d+1)) (Fin (d+1)) ℤ :=
  fun i => Fin.cases 0 (fun j => Fin.lastCases 0 (fun k => A k j) i)

def mix {d : ℕ} (A : Matrix (Fin d) (Fin d) ℤ) (t : ℤ) := (1 : Matrix _ _ ℤ) + t • shifted A

def weight {d : ℕ} (A : Matrix (Fin d) (Fin d) ℤ) (t : ℤ) (i : Fin (d+1)) : ℤ :=
  (mix A t).adjugate 0 ⬝ᵥ toSum (Pi.single i 1)

def travel {d : ℕ} (A : Matrix (Fin d) (Fin d) ℤ) (t : ℤ) (z : Fin d → ℤ) : Fin (d+1) → ℤ :=
  fun i => t * balance (A *ᵥ z) i + fromSum (Fin.cons 0 z) i

end E1Construction
