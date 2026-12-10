import Submission.Conull8
import Submission.Physical8

/-! Stable small-universe statement of the arithmetic exclusion used at the concrete source. -/
namespace Erdos101.Stationary8
open PrimaryType8 Stencil8 ActiveChart8 Physical8 MeasureTheory SquareErgodic15

/-- Exclude the positive law of the very same chamber, with physical input on its
original worlds. No drawing outside the selected sites and no measurable choice of
plots is requested here. All source, label and ordinal-event types at the concrete
finite-sequence application live in `Type`. -/
def NoChamber : Prop :=
  ∀ {Ω ι : Type} [MeasurableSpace Ω] [Countable ι] {A : FieldFamily Ω ι}
    {μ : Measure Ω} (B : ZAction μ) (C : Coordinates A Lattice) (T : Moves C B.run)
    (J : Chamber B C (fun w => Nonempty (Region.{0,0,0} C w))), J.Law T → False

end Erdos101.Stationary8
