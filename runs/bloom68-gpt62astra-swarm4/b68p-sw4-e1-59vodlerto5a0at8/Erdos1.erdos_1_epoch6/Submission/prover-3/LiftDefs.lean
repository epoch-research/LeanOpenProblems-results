import FormalConjecturesUtil

/-! # Padded triangular matrices and their normal weights -/
namespace DSSCounter

/-- Pad a square matrix by a zero first row and a zero last column. -/
def lpad {d : ℕ} (C : Matrix (Fin d) (Fin d) ℤ) : Matrix (Fin (d+1)) (Fin (d+1)) ℤ :=
  Fin.cons 0 (fun i => Fin.snoc (α := fun _ => ℤ) (C i) 0)

/-- Coordinates after replacing the last entry by the sum and cycling it to the front. -/
def rotateSum {d : ℕ} (z : Fin (d + 1) → ℤ) : Fin (d + 1) → ℤ :=
  Fin.cons (∑ i, z i) (fun i => z i.castSucc)

/-- The special unipotent matrix used for the saturated lifting. -/
def uLift {d : ℕ} (C : Matrix (Fin d) (Fin d) ℤ) (t : ℤ) : Matrix (Fin (d+1)) (Fin (d+1)) ℤ :=
  1 + t • lpad C

/-- The inverse defined by nilpotence: `L^(d+1) = 0` for `L = lpad C`. -/
def invLift {d : ℕ} (C : Matrix (Fin d) (Fin d) ℤ) (t : ℤ) :
    Matrix (Fin (d+1)) (Fin (d+1)) ℤ :=
  ∑ j ∈ Finset.range (d+1), ((-t)^j : ℤ) • lpad C ^ j

/-- The normal in the original coordinates. -/
def liftWeight {d : ℕ} (C : Matrix (Fin d) (Fin d) ℤ) (t : ℤ) (i : Fin (d+1)) : ℤ :=
  invLift C t (Fin.last d) 0 + Fin.snoc (α := fun _ => ℤ)
    (fun j => invLift C t (Fin.last d) j.succ) 0 i

end DSSCounter
