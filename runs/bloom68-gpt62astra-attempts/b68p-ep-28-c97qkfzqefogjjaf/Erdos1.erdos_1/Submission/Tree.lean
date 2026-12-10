import Submission.Core

/-!
# Integer counts on a complete binary tree

`Leaf d` and `Node d` index the leaves and the internal nodes, respectively.
`haar d` takes an integer count at each leaf and at every node records the
count in its left subtree minus the count in its right subtree. `height` adds
one for every left turn on the path from the root and subtracts one for every
right turn.
-/

namespace DSS

@[reducible] def Leaf : ℕ → Type
  | 0 => Unit
  | d + 1 => Leaf d ⊕ Leaf d

@[reducible] def Node : ℕ → Type
  | 0 => Empty
  | d + 1 => Unit ⊕ (Node d ⊕ Node d)

instance leafFin (d : ℕ) : Fintype (Leaf d) := by
  induction d with
  | zero => exact inferInstanceAs (Fintype Unit)
  | succ d ih => exact inferInstanceAs (Fintype (Leaf d ⊕ Leaf d))

instance nodeFin (d : ℕ) : Fintype (Node d) := by
  induction d with
  | zero => exact inferInstanceAs (Fintype Empty)
  | succ d ih => exact inferInstanceAs (Fintype (Unit ⊕ (Node d ⊕ Node d)))

def haar : (d : ℕ) → (Leaf d → ℤ) → Node d → ℤ
  | 0, _ => fun i => nomatch i
  | d + 1, c => Sum.elim (fun _ => (∑ p : Leaf d, c (.inl p)) - ∑ p : Leaf d, c (.inr p))
      (Sum.elim (haar d (c ∘ Sum.inl)) (haar d (c ∘ Sum.inr)))

def height : (d : ℕ) → Leaf d → ℤ
  | 0, _ => 0
  | d + 1, p => Sum.elim (fun q => height d q + 1) (fun q => height d q - 1) p

end DSS
