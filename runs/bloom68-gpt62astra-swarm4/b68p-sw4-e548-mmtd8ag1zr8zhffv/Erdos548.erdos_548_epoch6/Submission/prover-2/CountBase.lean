import Submission.Lubell

/-! # Lubell deficits over oriented edges -/

open Finset SimpleGraph
namespace Erdos548

/-- The number of failed marked-edge trials, with each interior set weighted
by the number of linear orders giving that set at a fixed pivot. -/
noncomputable def badCount {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] (P : W → W → Finset W → Prop) : ℕ :=
  ∑ v, ∑ u ∈ G.neighborFinset v, lubCount ((Finset.univ.erase u).erase v) (fun S => ¬ P u v S)

end Erdos548
