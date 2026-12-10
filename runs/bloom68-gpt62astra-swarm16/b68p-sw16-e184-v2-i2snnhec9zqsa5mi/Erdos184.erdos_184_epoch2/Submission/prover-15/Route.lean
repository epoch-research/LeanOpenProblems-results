import FormalConjecturesUtil
/-! Transitions on an orientation of an even graph. -/
namespace EGBip
open SimpleGraph
open scoped Classical
universe u
variable {V : Type u}
/-- The orientation is balanced by an edge successor which is a permutation. -/
structure Route (G : SimpleGraph V) where
  E : Finset (V × V)
  covers : ∀ x y, G.Adj x y ↔ (x,y) ∈ E ∨ (y,x) ∈ E
  asymm : ∀ x y, (x,y) ∈ E → (y,x) ∉ E
  next : Equiv.Perm (↥E)
  join' : ∀ e, ((next e).1).1 = e.1.2
/-- A transition at which the next second vertex is not strictly above the current first. -/
noncomputable def Route.bad {G : SimpleGraph V} [LinearOrder V] (R : Route G) : ℕ :=
  (Finset.univ.filter (fun e : R.E ↦ ((R.next e).1).2 ≤ e.1.1)).card
end EGBip
