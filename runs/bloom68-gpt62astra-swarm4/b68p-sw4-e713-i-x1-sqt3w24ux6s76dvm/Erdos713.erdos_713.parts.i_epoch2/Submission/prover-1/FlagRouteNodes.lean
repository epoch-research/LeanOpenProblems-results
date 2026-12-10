import Submission.FlagRouteBase

/-! # Exact outward routes in the concrete guarded graph's core -/
namespace FlagWalk
open FlagGraph713 Finset Function SimpleGraph

abbrev RouteNode (k : ℕ) := Slot k ⊕ Fin 8

def routeArc {k : ℕ} : RouteNode k → RouteNode k → Prop
  | .inl a,.inl b => forward a b
  | .inl (.inr (e,j)),.inr l => e.val.2 = l ∧ j = Fin.last k
  | _,_ => False

structure FlagRoute {V : Type*} {G : SimpleGraph V} (C : Complex G) (k : ℕ) where
  route : RouteNode k → C.F
  disjoint : Injective (labels C route)
  linked : ∀ {i j}, routeArc i j → Cross C (route i) (route j)

/-- All routed labels, the hinge, and every new guard label. -/
def guardBudget (k : ℕ) : ℕ :=
  2 * Fintype.card (RouteNode k) + 3 + Fintype.card (CL k) * (1 + 2 * pages k)

end FlagWalk
