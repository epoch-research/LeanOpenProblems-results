import FormalConjecturesUtil

/-! # A binary-tree block of the integer lattice

`Ix b` indexes the leaves of a perfect tree of depth `b`. The same type indexes
one total row and one contrast row per internal node: on joining two trees,
the two old total rows become their sum and their difference.
-/

namespace HaarCube

def Ix : ℕ → Type
  | 0 => Unit
  | b+1 => Sum (Ix b) (Ix b)

instance ixFintype : (b : ℕ) → Fintype (Ix b)
  | 0 => inferInstanceAs (Fintype Unit)
  | b+1 => by letI := ixFintype b; exact inferInstanceAs (Fintype (Ix b ⊕ Ix b))

noncomputable instance (b : ℕ) : DecidableEq (Ix b) := Classical.decEq _

def root : (b : ℕ) → Ix b
  | 0 => ()
  | b+1 => Sum.inl (root b)

/-- Send the leaf entries to their total and all the left-minus-right subtree totals. -/
noncomputable def haar : (b : ℕ) → Matrix (Ix b) (Ix b) ℤ
  | 0 => fun _ _ => 1
  | b+1 => fun i j => match i, j with
    | .inl u, .inl v => haar b u v
    | .inl u, .inr _ => if u = root b then 1 else 0
    | .inr u, .inl _ => if u = root b then 1 else 0
    | .inr u, .inr v => if u = root b then -1 else haar b u v

/-- Number of left steps minus number of right steps on a leaf path. -/
def score : (b : ℕ) → Ix b → ℤ
  | 0, _ => 0
  | b+1, .inl j => score b j + 1
  | b+1, .inr j => score b j - 1

noncomputable def active (b : ℕ) (d : ℕ) : Finset (Ix b) :=
  Finset.univ.filter (fun j => score b j ≤ -(d : ℤ))

/-- For input vectors `(v,w)`, the top output is `v` at active leaves and
`2v` elsewhere. Put `Q = 2` at active leaves and `Q = 1` elsewhere. The
bottom output is twice the total of `w` at the root row, and the negative
contrasts of `v - Qw` at the remaining rows. Thus a ternary output imposes
both zero total on `w` and balanced integer splits on `v - Qw`. -/
noncomputable def blockMat (b d : ℕ) : Matrix (Ix b ⊕ Ix b) (Ix b ⊕ Ix b) ℤ :=
  Matrix.fromBlocks (Matrix.diagonal fun j => if j ∈ active b d then 1 else 2) 0
    (fun i j => if i = root b then 0 else -haar b i j)
    (fun i j => if i = root b then 2 else haar b i j * (if j ∈ active b d then 2 else 1))

end HaarCube
