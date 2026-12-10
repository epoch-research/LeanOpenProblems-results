import Submission.Scratch7Core.Prepared
import Submission.Scratch7Core.OrdinaryRestrict

/-! # A genuine full-plane model supplies an ergodic connected lattice core

Only stationarity is restricted to the lattice. Ergodicity on the final lattice
core comes from component selection on its *own* law after pruning.
-/

namespace Erdos101.Ordinary29
open MeasureTheory
universe u

theorem OrdinaryModel.exists_prepared_plane {Ω : Type u} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [AddAction Plane Ω] {P : Measure Ω} [IsProbabilityMeasure P] (O : OrdinaryModel (AddMonoidHom.id Plane) P) :
    Nonempty Prepared.{u} :=
  letI := AddAction.compHom Ω lattice
  O.onLattice.exists_prepared
end Erdos101.Ordinary29
