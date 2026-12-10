import FormalConjecturesUtil

/-! Finite routing definitions for the dense-expander reduction. -/
namespace EGRoute
open Finset SimpleGraph
universe u
variable {V : Type u} [Fintype V]

/-- Every vertex cut has at least `a` times its smaller-side size edges. -/
def Expands (G : SimpleGraph V) (a : ℕ) : Prop :=
  open scoped Classical in
  ∀ X : Finset V, a * min X.card Xᶜ.card ≤ (G.interedges X Xᶜ).card

/-- Descending levels for a route from `y` to `x`, with low level reserved for intact neighbors of
`x`. Rank zero is assigned only to vertices adjacent to `x`; `y` has positive rank. -/
structure Scaffold (G : SimpleGraph V) (x y : V) (L k : ℕ) where
  level : V → ℕ
  bounded : ∀ v, level v ≤ L
  first : ∀ v, level v = 0 → G.Adj v x
  start : 0 < level y
  down : open scoped Classical in ∀ v, 0 < level v →
    k ≤ (Finset.univ.filter (fun w : V ↦ G.Adj v w ∧ level w < level v)).card

/-- Every positive-level vertex has many lower neighbors of each color. -/
def Colorful {G : SimpleGraph V} {x y : V} {L k : ℕ} (R : Scaffold G x y L k)
    (c : V → Fin 4) (h : ℕ) : Prop :=
  open scoped Classical in ∀ v, 0 < R.level v → ∀ i : Fin 4,
    h ≤ (Finset.univ.filter (fun w : V ↦ G.Adj v w ∧ R.level w < R.level v ∧ c w = i)).card

/-- A simple path described as a list of vertices; adjacency of consecutive vertices is checked by
`List.IsChain`. Either endpoint may be used as part of a turn, and all internal vertices are distinct. -/
structure RPath (G : SimpleGraph V) (x y : V) where
  verts : List V
  nodup : verts.Nodup
  chain : verts.IsChain G.Adj
  head_eq : verts.head? = some x
  last_eq : verts.getLast? = some y

end EGRoute
