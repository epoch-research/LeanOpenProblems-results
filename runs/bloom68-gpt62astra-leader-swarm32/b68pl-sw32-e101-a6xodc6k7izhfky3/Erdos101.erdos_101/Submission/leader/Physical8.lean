import Submission.RetainedPlot14
import Submission.PlanePatch12
import Submission.Stencil8

/-! The retained physical web at one original world. Only its selected sites are drawn
in the named primary field; event surjectivity refers to the full, pre-selection web. -/
namespace Erdos101.Physical8
open PrimaryType8 Stencil8 Retained14
noncomputable section

universe vL vE vP uΩ uι
variable {Ω : Type uΩ} {ι : Type uι} [MeasurableSpace Ω] {A : FieldFamily Ω ι}

/-- The two original coordinates of a slot at a selected site. -/
def raw (C : Coordinates A Grid) (w : Ω) (a : Slot (fun z => w ∈ C.marked z)) :
    (A.D w).CoordField × (A.D w).CoordField :=
  ((A.D w).x (C.name a.1.val a.2 0), (A.D w).x (C.name a.1.val a.2 1))

abbrev Raw (C : Coordinates A Grid) (w : Ω) := raw C w

/-- Regard a selected slot as an old slot without changing its lattice point or role. -/
abbrev liftSlot {sel old : Grid → Prop} (inc : ∀ z, sel z → old z) (a : Slot sel) : Slot old :=
  (⟨a.1.val, inc _ a.1.prop⟩, a.2)

-- The three witness universes are fixed independently by the source, not inferred
-- from the universe of `Region C w` (which only sees their maximum).
set_option linter.checkUnivs false in
/-- Physical input for a single world. The old web need not be measurable as a choice
of labels. Its selected point equalities are compared on the actual named field. -/
structure Region (C : Coordinates A Grid) (w : Ω) where
  old : Grid → Prop
  Phys : Type vP
  L : Type vL
  E : Type vE
  pt0 : Slot old → Phys
  Y : Plot old pt0 L E
  onto : Function.Surjective Y.ev
  pair : Seed.PairLinear (fun l e => l ∈ Y.W.rows e)
  listed : ∀ l z, l ∈ Y.W.rows (Y.ev z) ↔ ∃ i, Y.name (z, i) = l
  inc : ∀ z, w ∈ C.marked z → old z
  sat : ∀ a b : Slot old, w ∈ C.marked a.1.val → pt0 a = pt0 b → w ∈ C.marked b.1.val
  cmp : ∀ a b : Slot (fun z => w ∈ C.marked z),
    pt0 (liftSlot inc a) = pt0 (liftSlot inc b) ↔ raw C w a = raw C w b
  drawn : @PrimaryGeo12.FinitelyDrawn _ _ _ (A.S w).order (A.S w).strictOrdered (raw C w)

/-- The restriction keeps the original frequency web and uses selected primary points. -/
def Region.selected {C : Coordinates A Grid} {w : Ω} (R : Region.{vL, vE, vP} C w) :
    Plot (fun z => w ∈ C.marked z) (raw C w) R.L R.E :=
  R.Y.restrict R.inc (raw C w) R.cmp

end
end Erdos101.Physical8
