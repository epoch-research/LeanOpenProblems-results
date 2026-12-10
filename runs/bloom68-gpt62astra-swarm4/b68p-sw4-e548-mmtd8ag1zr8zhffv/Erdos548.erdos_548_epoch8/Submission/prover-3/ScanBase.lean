import FormalConjecturesUtil

/-! # Parent-first scan plans and their blockwise permutation words -/

namespace Erdos548.Scan

variable {V W : Type*}

/-- In a parent-first edge list every edge joins an earlier label to a new one. -/
def Valid (seen : List V) : List (V × V) → Prop
  | [] => True
  | e :: es => e.1 ∈ seen ∧ e.2 ∉ seen ∧ Valid (e.2 :: seen) es

def labels (r : V) (es : List (V × V)) : List V := r :: es.map Prod.snd

/-- Emitted child and its block of rejected letters, by child label. -/
def segment (f : V → W) (b : V → List W) (es : List (V × V)) : List W :=
  es.flatMap fun e => b e.2 ++ [f e.2]

def word (r : V) (es : List (V × V)) (f : V → W) (b : V → List W) (tail : List W) : List W :=
  f r :: (segment f b es ++ tail)

def Rejects (G : SimpleGraph W) (es : List (V × V)) (f : V → W) (b : V → List W) : Prop :=
  ∀ e ∈ es, ∀ x ∈ b e.2, ¬G.Adj (f e.1) x

def Follows (G : SimpleGraph W) (es : List (V × V)) (f : V → W) : Prop :=
  ∀ e ∈ es, G.Adj (f e.1) (f e.2)

end Erdos548.Scan
