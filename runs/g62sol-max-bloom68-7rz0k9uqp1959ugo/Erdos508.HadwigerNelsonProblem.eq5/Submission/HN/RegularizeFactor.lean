import Submission.HN.RegularizeFactorSample
import Submission.HN.OrbitMidpointAlgebraic

/-!
# Entropy-free closed transfer on the ordinary plane

The elementary radial Hilbert coefficient identity supplies the only input
to the positive continuous-factor construction. The resulting exact
Lebesgue-measurable palette respects the given closed lists everywhere.
-/

namespace HN.OpenNormalize

open HN.Regularize

/-- Feasible closed lists for the ordinary unit graph have an exact,
Lebesgue-measurable palette on the same lists. -/
theorem closedTransfer : ClosedTransfer := by
  apply closedTransfer_of_unitCoefficient
  intro c L v hv a ha
  have hne : a ≠ 0 := by
    intro h
    rw [h, Subalgebra.coe_zero, norm_zero] at ha
    exact zero_ne_one ha
  exact HN.Orbit.Action.inner_algContinuousProjection_translate_eq_ofAlgFrames L.frameRep v hv hne

end HN.OpenNormalize
