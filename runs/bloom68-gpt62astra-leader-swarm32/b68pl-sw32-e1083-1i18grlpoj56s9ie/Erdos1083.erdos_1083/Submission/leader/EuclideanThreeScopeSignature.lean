import FormalConjecturesUtil
import Submission.RadialPhysicalScope

/-! # The native Euclidean three-space radial supplier at the retained-cloud scale

This module does not import clipping, interpolation, or the stationary supplier. Both
the model-facing row consumer and the stationary theorem can import this signature.
-/

namespace Erdos1083.EuclideanThreeRows
open Filter Finset
open scoped EuclideanGeometry

/-- The conclusion of `Radial3Space.euclidean` at `A=2`, `T=16`, using the upstream
pin certificate and its original-scale budget. -/
def Scope (η : ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ Q : Finset (ℝ^3), Q.card ≤ n → n ≤ 2*Q.card →
    (distinctDistances Q : ℝ) ≤ (n : ℝ)^(2/3 : ℝ) →
    (∃ G, RadialScope.Typical Q (fun p ↦ p.ofLp) G (RadialScope.budget η n)) ∧
      16*(RadialScope.budget η n+1)+16 ≤ ⌊(n:ℝ)^(2/3+η)⌋₊

end Erdos1083.EuclideanThreeRows
