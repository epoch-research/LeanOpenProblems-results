import Submission.E101.Process.OrbitLimitAverage
import Submission.E101.Process.EncodeBoundary

/-! # The encoder uses exactly the centered Følner windows of the orbit theorem

`rootWindow L = [-L-2,L+2]² ∩ ℤ²`. `rootWindow_boundary_card` bounds the
symmetric difference by `2 * (|g₁| + |g₂|) * (2*L+5)`; `rootWindow_card`
gives volume `(2*L+5)^2`. No comparison with a different rooting law is needed.
-/

namespace E101.Process
open Filter Topology TopologicalSpace MeasureTheory

/-- The existing product measurable space is the Borel space of the product topology. -/
instance Code.instBorelSpace : BorelSpace Code := by
  let : BorelSpace (Cell → Tile) := inferInstance
  exact Prod.borelSpace

instance Code.instStandardBorelSpace : StandardBorelSpace Code := by
  let := metrizableSpaceMetric Code
  infer_instance

/-- In particular the radii need not grow monotonically, or take every integer value. -/
theorem rootWindow_vanishingBoundary {r : ℕ → ℕ} (hr : Tendsto r atTop atTop) :
    VanishingBoundary (fun n ↦ rootWindow (r n)) :=
  fun g ↦ (tendsto_rootWindow_boundary g).comp hr

/-- Identity of the actual measures, including multiplicities, not just of their supports. -/
theorem orbitLaw_encode {gap c B : ℝ} (S : Restart.Sample gap c B) :
    orbitLaw Code.shift (rootWindow S.L) (rootWindow_nonempty S.L) (encode S) = rootLaw S := rfl

end E101.Process
