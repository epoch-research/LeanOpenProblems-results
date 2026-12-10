import Submission.WireExpand.RobustRoute
import Submission.WireExpand.GeoLeg
import Submission.WireExpand.FinRoute

/-! # Realization of both robust returns in the ordinary host

Only macros whose *own double* is robust are in the outer network. Its oriented
return therefore traverses no bad double. The repeated middle labels of a raw
macro are not used when appending its last turn.
-/

noncomputable section
open scoped Classical

namespace Erdos713.WireExpand

open WireConflict

variable {P : Type*} {R : P → P → Prop} {G : SimpleGraph P}

/-- The two state shores are copies of the same kind of geometric line star. -/
def doubleBip (R : P → P → Prop) : Bip (WGeo.Star R) (WGeo.Star R) (WGeo.Double R) :=
  ⟨WGeo.Double.A, WGeo.Double.C⟩

/-- The macro bipartite system is restricted BEFORE searching for the return word. -/
def macroBip (dOK : WGeo.Double R → Prop) :
    Bip (WGeo.Star R) (WGeo.Star (WGeo.dual R)) {m : WGeo.Macro R // dOK m.d} :=
  ⟨fun m => m.1.d.A, fun m => m.1.B⟩

abbrev stride := 1999
abbrev macroBudget := 239840010
abbrev firstLength := 2 * stride
abbrev segmentLength := firstLength + 1
abbrev microBudget := expansionBudget stride segmentLength 5 5 macroBudget + 5

/-- Micro robustness is a property of actual geometric doubles, with middle star
as ordinary five-label footprint. -/
def DoubleGood (d : WGeo.Double R) : Prop :=
  (doubleBip R).Robust WGeo.Star.labels WGeo.Star.labels (fun e => e.M.labels)
    stride microBudget d

/-- Outer robustness, on the actual restricted macro system, with the final
line star C as footprint. -/
def MacroGood (m : {m : WGeo.Macro R // DoubleGood m.d}) : Prop :=
  (macroBip (@DoubleGood P R)).Robust WGeo.Star.labels WGeo.Star.labels (fun e => e.1.d.C.labels)
    stride macroBudget m

/-- Realize the `2·1999` turns of one robust omitted double, allowing the
external reserved set to contain any of its endpoint labels. -/
theorem double_route (hI : ∀ ⦃x y⦄, R x y → G.Adj x y) (d : WGeo.Double R)
    (good : DoubleGood d) (S : Finset P) (hS : S.card ≤ microBudget) :
    Nonempty (OrdRoute G (primal hI d.A) (primal hI d.C) firstLength S) := by
  apply realizeBip (doubleBip R) (n := stride) (ℓ := 2) (K := microBudget) (by decide)
    (primal hI) (primal hI) WGeo.Star.labels WGeo.Star.labels (fun e => e.M.labels)
    (primal_labels hI) (primal_labels hI) (fun e => (WGeo.Star.card_labels e.M).le)
    (fun m B _ => double_leg hI m B) d good S hS

/-- Every good macro has the declared 7994001-turn ordinary realization. A fresh
last turn at each interior C atom is protected from the *other* traversed atoms. -/
theorem macro_route (hI : ∀ ⦃x y⦄, R x y → G.Adj x y)
    (m : {m : WGeo.Macro R // DoubleGood m.d}) (good : MacroGood m)
    (S : Finset P) (hS : S.card ≤ macroBudget) :
    Nonempty (OrdRoute G (primal hI m.1.d.A) (dualStar hI m.1.B) (stride * segmentLength) S) := by
  apply realizeBip (macroBip (@DoubleGood P R)) (n := stride) (ℓ := segmentLength)
    (K := macroBudget) (by decide) (primal hI) (dualStar hI)
    WGeo.Star.labels WGeo.Star.labels (fun e => e.1.d.C.labels)
    (primal_labels hI) (dualStar_labels hI) (fun e => (WGeo.Star.card_labels e.1.d.C).le)
    ?_ m good S hS
  intro d B hB
  apply macro_leg hI d.1 B
  intro T hT
  exact double_route hI d.1.d d.2 T (hT.trans (Nat.add_le_add_right hB 5))

/-- Ready for the terminal prefix in `WireAssembly.copyH_of_private`. -/
theorem double_private (hI : ∀ ⦃x y⦄, R x y → G.Adj x y) (d : WGeo.Double R)
    (good : DoubleGood d) {K : ℕ} (hK : K ≤ microBudget) :
    WireRouteConcat.Private (StarStep G) 3998 K d.A.lab d.C.lab :=
  OrdRoute.private_of_supply (G := G) (n := firstLength) (a := primal hI d.A)
    (z := primal hI d.C) (K := K) (fun S hS => double_route hI d good S (hS.trans hK))

/-- Ready for any of the six true secants, with the full ordinary-label budget. -/
theorem macro_private (hI : ∀ ⦃x y⦄, R x y → G.Adj x y)
    (m : {m : WGeo.Macro R // DoubleGood m.d}) (good : MacroGood m) :
    WireRouteConcat.Private (StarStep G) 7994001 239840010 m.1.d.A.lab m.1.B.lab :=
  OrdRoute.private_of_supply (G := G) (n := stride * segmentLength) (a := primal hI m.1.d.A)
    (z := dualStar hI m.1.B) (K := macroBudget) (macro_route hI m good)

end Erdos713.WireExpand
