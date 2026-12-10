import Mathlib

namespace ESCount

/-- A linear ordering of all host vertices. -/
abbrev Word (n : ℕ) := {l : List (Fin n) // l.Perm (List.finRange n)}

/-- A word and a marked neighbor of its initial symbol. -/
abbrev Marked {n : ℕ} (G : SimpleGraph (Fin n)) :=
  {q : Word n × Fin n // ∃ x t, q.1.val = x :: t ∧ G.Adj x q.2}

/-- Each instruction consumes its indexed block of skipped symbols and emits its child. -/
def body {V : Type*} (a : ℕ → V) (B : ℕ → List V) (L : List (ℕ × ℕ)) : List V :=
  L.flatMap fun t => B t.1 ++ [a t.2]

/-- Natural schedule on steps `1,...,j`. -/
def orig (j : ℕ) : List (ℕ × ℕ) := (List.range' 1 j).map fun i => (i,i)

/-- The pivot of each block must already be known. -/
def Ordered (p : ℕ → ℕ) : List ℕ → List (ℕ × ℕ) → Prop
  | _, [] => True
  | known, (i,c) :: l => p i ∈ known ∧ Ordered p (c :: known) l

end ESCount
