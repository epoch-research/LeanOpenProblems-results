import FormalConjecturesUtil

/-! # The double-square obstruction

`J` is a bipartite incidence graph. Its first part consists of the eight
corners of two squares and five colors. Read the colors around the two
squares as `(h,k,l,m₀)` and `(h,k,l,m₁)`: the terminals differ, but the
first three colors agree. Each side of each square is a gate. Its two
vertices in the other part are each adjacent to both corners and the color
of that side. Thus `J` has 29 vertices and 48 edges.

In the ternary construction a gate forces its three incident anchors to
sum to zero. Going around a square forces its terminal to be `h-k+l`,
which is incompatible with the two distinct terminals of `J`.
-/

namespace E713

abbrev Gate := Fin 2 × Fin 4
abbrev Anchor := Gate ⊕ Fin 5
abbrev Witness := Gate × Fin 2
abbrev VJ := Anchor ⊕ Witness

def color (g : Gate) : Fin 5 :=
  if h : g.2.val < 3 then ⟨g.2.val, by omega⟩ else ⟨3 + g.1.val, by have := g.1.isLt; omega⟩

def AtGate (a : Anchor) (g : Gate) : Prop := match a with
  | .inl s => s = g ∨ s = (g.1, g.2 + 1)
  | .inr i => i = color g

def J : SimpleGraph VJ where
  Adj
    | .inl a, .inr w => AtGate a w.1
    | .inr w, .inl a => AtGate a w.1
    | _, _ => False
  symm.symm := by intro x y; cases x <;> cases y <;> exact id
  loopless.irrefl := by intro x; cases x <;> exact id

open scoped Classical
noncomputable def cn {V : Type*} [Fintype V] (G : SimpleGraph V) (x y : V) : ℕ :=
  if x = y then 0 else ((G.neighborFinset x) ∩ (G.neighborFinset y)).card
noncomputable def tail {V : Type*} [Fintype V] (G : SimpleGraph V) (t : ℝ) : ℕ :=
  ∑ x : V, ∑ y : V, if t ≤ (cn G x y : ℝ) then cn G x y else 0

end E713
