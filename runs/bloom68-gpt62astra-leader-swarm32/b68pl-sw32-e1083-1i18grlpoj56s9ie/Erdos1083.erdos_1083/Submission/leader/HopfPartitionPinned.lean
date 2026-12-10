import Submission.HopfFiberAmbient
import Submission.PlanarSTFinal
import Submission.PinnedDot3ST

/-! # Planar incidence and pinned-sphere inputs for Hopf fiber pruning -/

namespace Erdos1083.HopfFiberMass
open Matrix

/-- The one-shot bound at every dyadic scale, in slope/intercept coordinates. -/
theorem partition : PartitionBound :=
  PlanarST.partitionParameterBound PlanarST.partition2D

private theorem pinnedDot_eq (v : PinnedDot3.Vec) : PinnedDot3.dot v = dotProduct v := by
  funext x
  simp [PinnedDot3.dot, dotProduct, Fin.sum_univ_three, add_assoc]

/-- The pinned `S²` bound, with the Hopf interface's matrix dot product. -/
theorem pinned : PinnedSphereBound := by
  intro W hW hunit
  simpa only [pinnedDot_eq] using
    PinnedDot3.pinned_of_dyadicLineBound partition hW
      (fun x hx ↦ by simpa only [pinnedDot_eq] using hunit x hx)

end Erdos1083.HopfFiberMass
