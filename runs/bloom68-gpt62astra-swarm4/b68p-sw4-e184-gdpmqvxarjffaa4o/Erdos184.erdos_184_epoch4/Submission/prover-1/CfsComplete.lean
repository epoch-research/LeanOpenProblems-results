import Submission.CfsMakePool
import Submission.CfsClose
import Submission.CfsCuts
import Submission.PacketStep

/-! # From a bounded-load path decomposition to the packet step -/

namespace EGApprox
universe u

/-- An expanding graph admits a small routing pool on which to close the client paths. -/
theorem localNearAll_of_fewPaths (h : FewPaths.{u}) : LocalNearAll.{u} := by
  intro V _ G k hk hn hex
  obtain ⟨U, _, hsize, hr⟩ := exists_cfsRoutable G Finset.univ k hk
    (by simpa only [Finset.card_univ] using hn) hex
  exact cfs_close h G k hk hn U hsize hr

/-- The cut recursion extends the local estimate to all finite graphs. -/
theorem nearAll_of_fewPaths (h : FewPaths.{u}) : Erdos184.NearAllBound.{u} 1 1000 :=
  globalNearAll_one_1000 (localNearAll_of_fewPaths h)

/-- The near-all constants give packet cost `8 + (1 + 1000) = 1009`. -/
theorem packetStep_of_fewPaths : FewPaths.{u} → Erdos184.PacketStep.{u} 1009 18 2 :=
  fun h ↦ Erdos184.packetStep_of_nearAllBound (nearAll_of_fewPaths h)

end EGApprox
