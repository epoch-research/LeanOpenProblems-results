import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

namespace HN.Orbit

/-- A translation action by linear isometries. No continuity is assumed. -/
structure Action (A H : Type*) [AddGroup A] [NormedAddCommGroup H] [NormedSpace ℝ H] where
  T : A → H ≃ₗᵢ[ℝ] H
  zero_apply : ∀ x, T 0 x = x
  add_apply : ∀ a b x, T (a + b) x = T a (T b x)

end HN.Orbit
