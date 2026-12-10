import Submission.MaxBase21
import Submission.Bilateral15
namespace Erdos101.Seed.Ordinal
open MeasureTheory SquareErgodic15
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
theorem maxBounds (A : ZAction μ) : MaxBounds μ A.run where
  grid f hm hi hp ha hc := by
    simpa only [ZAction.centeredAverage, ZAction.catalogue, Nat.cast_add, Nat.cast_one]
      using A.centered_uniform_bad_tails f hm hi hp ha hc
  leaf _ hV := Bilateral15.uniform_leaf hV

theorem maxBounds_of_run (s : Lattice → Ω → Ω) (h0 : s 0 = id)
    (hs : ∀ u v x, s (u+v) x = s v (s u x)) (hp : ∀ z, MeasurePreserving (s z) μ μ) :
    MaxBounds μ s := maxBounds ⟨s,h0,hs,hp⟩
end Erdos101.Seed.Ordinal
#print axioms Erdos101.Seed.Ordinal.maxBounds
