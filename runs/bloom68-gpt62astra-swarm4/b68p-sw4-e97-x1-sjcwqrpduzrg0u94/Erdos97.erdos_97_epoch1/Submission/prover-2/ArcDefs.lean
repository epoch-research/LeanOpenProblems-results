import FormalConjecturesUtil

/-!
# Data for a finite unit-distance construction

`Base` records the two ends of each edge of a finite bipartite graph. A state of its
`Lift` has a marked vertex and an edge decoration. Moving the mark from left to right
adds one to just the entry indexed by the traversed edge. A `Shape` records separated
arc positions for the base types; a `Metric` places the decorated states on those arcs.
-/

namespace Arc97

structure Base (V E : Type) where
  left : E → V
  right : E → V
  side : V → Bool
  sideL : ∀ e, side (left e) = false
  sideR : ∀ e, side (right e) = true
  simple : ∀ e f, left e = left f → right e = right f → e = f

def Base.head {V E : Type} (G : Base V E) (o : E → Bool) (e : E) : V :=
  if o e then G.right e else G.left e

structure Seed {V E : Type} (G : Base V E) where
  mark : V
  ori : E → Bool
  incoming : ∀ v, ∃ f : Fin 4 → E, Function.Injective f ∧ ∀ i, G.head ori (f i) = v

structure Digits {V E : Type} (G : Base V E) where
  label : V → Finset ℕ
  sep : ∀ v w, G.side v = G.side w → label v = label w → v = w
  cover : ∀ e, ∃ i, i ∉ label (G.right e) ∧ label (G.left e) = insert i (label (G.right e))

structure Shape {V E : Type} (G : Base V E) where
  x : V → ℝ
  h : V → ℝ
  separated : ∀ v w, v ≠ w → G.side v = G.side w → |h v - h w| < 2*(x v-x w)^2
  forward : ∀ e, 0 < x (G.left e) - x (G.right e)
  height : ∀ e, h (G.left e) + h (G.right e) = (x (G.left e) - x (G.right e))^2

structure Deco (S : Type) {V E : Type} (G : Base V E) where
  typ : S → V
  c : S → E → ℝ

def Deco.Move {S V E : Type} {G : Base V E} (D : Deco S G) (s z : S) (e : E) : Prop := by
  classical
  exact D.typ s = G.left e ∧ D.typ z = G.right e ∧ ∀ f, D.c z f = D.c s f + (if f = e then 1 else 0 : ℝ)

structure Lift (S : Type) {V E : Type} (G : Base V E) extends Deco S G where
  start : S
  closedMoves : ∀ s, ∃ f : Fin 4 → S, Function.Injective (fun i ↦ typ (f i)) ∧
    ∀ i, ∃ e, toDeco.Move s (f i) e ∨ toDeco.Move (f i) s e

structure Metric {S V E : Type} {G : Base V E} (D : Deco S G) where
  r : V → ℝ
  ang : S → ℝ
  pos : ∀ v, 0 < r v
  exposed : ∀ s z, D.typ s ≠ D.typ z → r (D.typ z) * Real.cos (ang z - ang s) < r (D.typ s)
  unitDist : ∀ s z e, D.Move s z e → r (D.typ s)^2 + r (D.typ z)^2 -
    2 * r (D.typ s) * r (D.typ z) * Real.cos (ang z - ang s) = 1

end Arc97
