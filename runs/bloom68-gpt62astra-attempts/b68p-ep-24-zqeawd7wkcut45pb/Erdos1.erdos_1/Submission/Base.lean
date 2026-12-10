import Mathlib

/-! The coordinates in one block are a tag and the internal vertices of a
complete binary tree. An entry of `path` is zero off the leaf's path and
records the chosen sign at vertices on the path. -/

namespace Erdos1Construction

open Finset

/-- A leaf in the complete depth-`d` tree. -/
def Leaf : ℕ → Type
  | 0 => Unit
  | d+1 => Leaf d ⊕ Leaf d

/-- Internal vertices, with the root indexed by `none` at positive depth. -/
def Node : ℕ → Type
  | 0 => Empty
  | d+1 => Option (Node d ⊕ Node d)

instance leafFT : (d : ℕ) → Fintype (Leaf d)
  | 0 => inferInstanceAs (Fintype Unit)
  | d+1 => letI := leafFT d; inferInstanceAs (Fintype (Leaf d ⊕ Leaf d))

instance nodeFT : (d : ℕ) → Fintype (Node d)
  | 0 => inferInstanceAs (Fintype Empty)
  | d+1 => letI := nodeFT d; inferInstanceAs (Fintype (Option (Node d ⊕ Node d)))

def path : (d : ℕ) → Leaf d → Node d → ℤ
  | 0, _, v => nomatch v
  | d+1, .inl p, v => match v with
    | none => 1
    | some (.inl j) => path d p j
    | some (.inr _) => 0
  | d+1, .inr p, v => match v with
    | none => -1
    | some (.inl _) => 0
    | some (.inr j) => path d p j

def walk : (d : ℕ) → Leaf d → ℤ
  | 0, _ => 0
  | d+1, .inl p => walk d p + 1
  | d+1, .inr p => walk d p - 1

/-- Rows of the integer leaf relation matrix, for price function `w`. -/
def row {d : ℕ} (w : Leaf d → ℤ) (p : Leaf d) (i : Option (Node d)) : ℤ :=
  i.elim (w p) (path d p)

/-- An integer combination of the leaf relations. -/
def flow {d : ℕ} (w u : Leaf d → ℤ) (i : Option (Node d)) : ℤ :=
  ∑ p, u p * row w p i

/-- A relation block, with a guaranteed minimum absolute sum `T` for every
nonzero row combination entirely within the ternary coordinate box. -/
structure Block (T : ℕ) where
  dim : ℕ
  mat : Matrix (Fin dim) (Fin dim) ℤ
  lower : mat.IsLowerTriangular
  posDiag : ∀ i, 1 ≤ mat i i
  short : ∀ z : Fin dim → ℤ, z ≠ 0 →
    (∀ i, |Matrix.vecMul z mat i| ≤ 1) → (T : ℤ) ≤ |∑ i, Matrix.vecMul z mat i|

end Erdos1Construction
