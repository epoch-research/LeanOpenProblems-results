import FormalConjecturesUtil

open SimpleGraph Finset Filter
open scoped Classical Topology

namespace E713

/-- The ordered-edge density, normalized by the 3/2 power of the vertex count. -/
noncomputable def rate {V : Type*} [Fintype V] (G : SimpleGraph V) : ℝ :=
  2 * (G.edgeFinset.card : ℝ) / ((Fintype.card V : ℝ) * Real.sqrt (Fintype.card V))

/-- Absence of a square, in the convenient common-neighbor formulation. -/
def Linear {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ ⦃x y a b : V⦄, G.Adj x a → G.Adj x b → G.Adj y a → G.Adj y b → x = y ∨ a = b

/-- Full independent blowup. -/
def blow {V : Type*} (G : SimpleGraph V) (t : ℕ) : SimpleGraph (V × Fin t) :=
  G.comap Prod.fst

/-- Side lines and diagonal joins of a quadrangle. The four base points have indices 0,...,3;
its diagonal points have indices 4,5,6. -/
def incD (x : Fin 7) (b : Fin 9) : Bool :=
  let rows : Vector (List (Fin 7)) 9 := #v[[0,1,4],[2,3,4],[0,2,5],[1,3,5],[0,3,6],[1,2,6],[4,5],[4,6],[5,6]]
  rows[b].contains x

def D : SimpleGraph (Fin 7 ⊕ Fin 9) where
  Adj
    | .inl x, .inr b | .inr b, .inl x => incD x b = true
    | _, _ => False
  symm := ⟨by rintro (x|x) (y|y) h <;> exact h⟩
  loopless := ⟨by rintro (x|x) h <;> exact h⟩

/-- A center edge with `s` disjoint length-three alternatives. -/
structure FanAt {V : Type*} (G : SimpleGraph V) (s : ℕ) (a c : V) where
  adj : G.Adj a c
  inner : Fin s × Bool ↪ V
  fresh : ∀ z, inner z ≠ a ∧ inner z ≠ c
  path : ∀ j, G.Adj a (inner (j,false)) ∧ G.Adj (inner (j,false)) (inner (j,true)) ∧
    G.Adj (inner (j,true)) c

def FanFree {V : Type*} (G : SimpleGraph V) (s : ℕ) : Prop :=
  ∀ a c, IsEmpty (FanAt G s a c)

/-- An order within relative distance 1/8 of a square of a power of two. -/
def planeOrder (n : ℕ) : Prop :=
  ∃ j : ℕ, 7 * 4^j ≤ 8*n ∧ 8*n ≤ 9 * 4^j

end E713
