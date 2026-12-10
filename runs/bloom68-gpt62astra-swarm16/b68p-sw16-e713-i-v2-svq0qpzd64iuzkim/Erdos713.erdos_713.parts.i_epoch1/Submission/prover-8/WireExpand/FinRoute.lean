import Submission.WireExpand.Ordinary
import Submission.WireRouteConcat

/-! # Ordinary routes as graph-assembly routes

This is the optional adapter to `Erdos713.WireRouteConcat`. Its only graph input
is a host simple graph. In particular this module does not need the definition of
the large wire graph, incidence geometry, or any conflict counting theorems.
-/

namespace Erdos713.WireExpand

variable {P : Type*} {G : SimpleGraph P} {a z : Star G} {n K : ℕ} {S F : Finset P}

/-- Unbundling a star does not change any of its ordinary labels. -/
@[simp] theorem Star.concat_labels (x : Star G) : WireRouteConcat.labels x.lab = x.labels := by
  ext p
  rw [WireRouteConcat.mem_labels, Star.mem_labels]

namespace OrdRoute

/-- The exact finite route consumed by ordinary graph assembly. Each step contains
both spoke families as well as all four crossover edges. -/
def toFinRoute (r : OrdRoute G a z n S) : WireRouteConcat.Route (StarStep G) n a.lab z.lab where
  state i := (r.state i).lab
  first := congrArg (fun x : Star G => (x.lab : Pos → P)) r.state_zero
  last := congrArg (fun x : Star G => (x.lab : Pos → P)) r.state_last
  step := r.starStep
  inj := r.embedding.injective

@[simp] theorem toFinRoute_state (r : OrdRoute G a z n S) (i : Fin (n + 1)) :
    r.toFinRoute.state i = (r.state i).lab := rfl

theorem toFinRoute_avoids (r : OrdRoute G a z n S) : r.toFinRoute.Avoids S := r.interior_avoid

/-- Supply a pinned route with the given footprint `F`. The blocker can meet either
endpoint, and no new role or extra blocker budget is charged by the adapter. -/
theorem protected_of_supply
    (supply : ∀ B : Finset P, B.card ≤ K → Disjoint B F → Nonempty (OrdRoute G a z n B)) :
    WireRouteConcat.Protected (StarStep G) n K a.lab z.lab F := by
  apply WireRouteConcat.Protected.iff_pick.mpr
  intro B hB hd
  obtain ⟨r⟩ := supply B hB hd
  exact ⟨r.toFinRoute, r.toFinRoute_avoids⟩

/-- The private supplier interface for the seven-wire assembly. -/
theorem private_of_supply
    (supply : ∀ B : Finset P, B.card ≤ K → Nonempty (OrdRoute G a z n B)) :
    WireRouteConcat.Private (StarStep G) n K a.lab z.lab :=
  protected_of_supply (fun B hB _ => supply B hB)

end OrdRoute

end Erdos713.WireExpand
