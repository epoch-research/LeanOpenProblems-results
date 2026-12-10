import Submission.Router

/-! # Brooms with an arbitrary branching profile -/

namespace E571

/-- The first vertex of a broom is the common neighbor of the `s` centers.
Each center then supports `t` arms of length `i`. -/
abbrev BroomNode (s t i : ℕ) := Unit ⊕ (Fin s ⊕ (Fin s × Fin t × Fin i))

def broomPos {s t i : ℕ} (b : Fin s) (a : Fin t) : Fin (i+1) → BroomNode s t i :=
  Fin.cases (.inr (.inl b)) (fun n => .inr (.inr (b, a, n)))

structure Broom {V : Type*} (G : SimpleGraph V) (s t i : ℕ) (Y Z : Finset V) where
  node : BroomNode s t i ↪ V
  avoid : ∀ idx, node idx ∉ Z
  adj : ∀ b, G.Adj (node (.inl ())) (node (.inr (.inl b)))
  along : ∀ b a (d : Fin i), G.Adj (node (broomPos b a d.castSucc))
    (node (broomPos b a d.succ))
  leaf_mem : ∀ b a, node (broomPos b a (Fin.last i)) ∈ Y

end E571
