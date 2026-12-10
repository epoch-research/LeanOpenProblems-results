import FormalConjecturesUtil

/-! Predicates for bicolorings on a vertex set and for testing bounded-length closed walks. -/

namespace E74Proof

open SimpleGraph

variable {V : Type*}

def ShortEven (G : SimpleGraph V) (L : ℕ) : Prop :=
  ∀ (v : V) (p : G.Walk v v), p.length ≤ L → Even p.length

def BicolOn (G : SimpleGraph V) (S : V → Prop) : Prop :=
  ∃ c : V → Fin 2, ∀ ⦃x y : V⦄, S x → S y → G.Adj x y → c x ≠ c y

def LocalDel (G : SimpleGraph V) (s : Finset V) (k : ℕ) : Prop :=
  ∃ D : Finset (Sym2 V), D.card ≤ k ∧ BicolOn (G.deleteEdges (↑D)) (fun v => v ∈ s)

def InBalls (G : SimpleGraph V) (C : Finset V) (r : ℕ) (v : V) : Prop :=
  ∃ a ∈ C, ∃ p : G.Walk a v, p.length ≤ r

/-- A length threshold sufficient to bicolor a union of `m` balls of radius `r`. -/
def ballCost : ℕ → ℕ → ℕ
  | 0, r => 2 * r + 1
  | m + 1, r => ballCost m (3*r+1) + ballCost m r + (2*r+1)

/-- At stage `i+1` there are at most one root plus `2*(i+2)^2` exceptional centers. -/
def scale (i : ℕ) : ℕ := ballCost (1 + 2*((i+2)*(i+2))) (i+1)

end E74Proof
