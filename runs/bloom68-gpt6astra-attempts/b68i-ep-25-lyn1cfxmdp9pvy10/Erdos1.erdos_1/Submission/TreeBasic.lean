import Mathlib

namespace Erdos1.TreeCodes

open scoped BigOperators

noncomputable section

inductive Tree where
  | empty : Tree
  | leaf : Tree
  | node : Tree → Tree → Tree
  deriving DecidableEq

def Vertex : Tree → Type
  | .empty => Empty
  | .leaf => Unit
  | .node l r => Unit ⊕ (Vertex l ⊕ Vertex r)

def Internal : Tree → Type
  | .empty => Empty
  | .leaf => Empty
  | .node l r => Unit ⊕ (Internal l ⊕ Internal r)

def Leaf : Tree → Type
  | .empty => Empty
  | .leaf => Unit
  | .node l r => Leaf l ⊕ Leaf r

instance vertexFintype (t : Tree) : Fintype (Vertex t) := by
  induction t with
  | empty => exact inferInstanceAs (Fintype Empty)
  | leaf => exact inferInstanceAs (Fintype Unit)
  | node l r hl hr =>
    letI := hl; letI := hr
    exact inferInstanceAs (Fintype (Unit ⊕ (Vertex l ⊕ Vertex r)))

instance internalFintype (t : Tree) : Fintype (Internal t) := by
  induction t with
  | empty => exact inferInstanceAs (Fintype Empty)
  | leaf => exact inferInstanceAs (Fintype Empty)
  | node l r hl hr =>
    letI := hl; letI := hr
    exact inferInstanceAs (Fintype (Unit ⊕ (Internal l ⊕ Internal r)))

instance leafFintype (t : Tree) : Fintype (Leaf t) := by
  induction t with
  | empty => exact inferInstanceAs (Fintype Empty)
  | leaf => exact inferInstanceAs (Fintype Unit)
  | node l r hl hr =>
    letI := hl; letI := hr
    exact inferInstanceAs (Fintype (Leaf l ⊕ Leaf r))

noncomputable instance vertexDecidableEq (t : Tree) : DecidableEq (Vertex t) := Classical.decEq _
noncomputable instance internalDecidableEq (t : Tree) : DecidableEq (Internal t) := Classical.decEq _
noncomputable instance leafDecidableEq (t : Tree) : DecidableEq (Leaf t) := Classical.decEq _

def leafEmbed : (t : Tree) → Leaf t → Vertex t
  | .empty, x => nomatch x
  | .leaf, _ => ()
  | .node l _, .inl x => .inr (.inl (leafEmbed l x))
  | .node _ r, .inr x => .inr (.inr (leafEmbed r x))

def internalEmbed : (t : Tree) → Internal t → Vertex t
  | .empty, x => nomatch x
  | .leaf, x => nomatch x
  | .node _ _, .inl _ => .inl ()
  | .node l _, .inr (.inl x) => .inr (.inl (internalEmbed l x))
  | .node _ r, .inr (.inr x) => .inr (.inr (internalEmbed r x))

def rootVector : (t : Tree) → Vertex t → ℤ
  | .empty, x => nomatch x
  | .leaf, _ => 1
  | .node _ _, .inl _ => 1
  | .node _ _, .inr _ => 0

def leafVector : (t : Tree) → Vertex t → ℤ
  | .empty, x => nomatch x
  | .leaf, _ => 1
  | .node _ _, .inl _ => 0
  | .node l _, .inr (.inl x) => leafVector l x
  | .node _ r, .inr (.inr x) => leafVector r x

def leafSum (t : Tree) (e : Vertex t → ℤ) : ℤ :=
  ∑ x : Leaf t, e (leafEmbed t x)

/-- The tree output: internal bit plus the signed sum of descendant terminal bits. -/
def output : (t : Tree) → (Vertex t → ℤ) → Internal t → ℤ
  | .empty, _, x => nomatch x
  | .leaf, _, x => nomatch x
  | .node l r, e, .inl _ => e (.inl ()) +
      leafSum l (fun x => e (.inr (.inl x))) - leafSum r (fun x => e (.inr (.inr x)))
  | .node l _, e, .inr (.inl x) => output l (fun y => e (.inr (.inl y))) x
  | .node _ r, e, .inr (.inr x) => output r (fun y => e (.inr (.inr y))) x

/-- No leaf-to-root feedback.  Columns send a chip to each retained child. -/
def downward : (t : Tree) → Matrix (Vertex t) (Vertex t) ℤ
  | .empty => fun x => nomatch x
  | .leaf => fun _ _ => 2
  | .node l r => fun i j => match i, j with
    | .inl _, .inl _ => 2
    | .inr (.inl x), .inl _ => -rootVector l x
    | .inr (.inr x), .inl _ => -rootVector r x
    | .inr (.inl x), .inr (.inl y) => downward l x y
    | .inr (.inr x), .inr (.inr y) => downward r x y
    | _, _ => 0

/-- Reduced Laplacian, one terminal edge returns to the root and one to the sink. -/
def laplacian (t : Tree) : Matrix (Vertex t) (Vertex t) ℤ :=
  downward t - Matrix.of (fun i j => rootVector t i * leafVector t j)

/-- Change from input bits to graph chips. -/
def theta : (t : Tree) → Matrix (Vertex t) (Vertex t) ℤ
  | .empty => fun x => nomatch x
  | .leaf => fun _ _ => 1
  | .node l r => fun i j => match i, j with
    | .inl _, .inl _ => 1
    | .inr (.inl x), .inl _ => -rootVector l x
    | .inr (.inl x), .inr (.inl y) => theta l x y
    | .inr (.inr x), .inr (.inr y) => theta r x y
    | _, _ => 0

def mass : Tree → ℝ
  | .empty => 0
  | .leaf => 1
  | .node l r => (mass l + mass r) / 2

def AllHeight : Tree → ℤ → Prop
  | .empty, _ => True
  | .leaf, h => h = 0
  | .node l r, h => AllHeight l (h - 1) ∧ AllHeight r (h + 1)

def graft : Tree → Tree → Tree
  | .empty, _ => .empty
  | .leaf, u => u
  | .node l r, u => .node (graft l u) (graft r u)

end

end Erdos1.TreeCodes
