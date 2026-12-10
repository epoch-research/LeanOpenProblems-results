import Submission.FewPaths
import Submission.CfsReservoir
import Submission.CfsClose
import Submission.CfsCuts
import Submission.PacketStep

/-! # The near-all bound from the bounded-load path decomposition -/

namespace EGApprox
universe u

/-- Close the client paths through a common reservoir in an expanding graph. -/
theorem localNearAll : LocalNearAll.{u} := by
  intro V _ G k hk hn hex
  obtain ⟨U, hsize, hr⟩ := exists_cfs_routable G k hk hn hex
  exact cfs_close fewPaths G k hk hn U hsize hr

/-- The cut recursion gives the packet step's near-all bound on every graph. -/
theorem nearAllBound_one_1000 : Erdos184.NearAllBound.{u} 1 1000 :=
  globalNearAll_one_1000 localNearAll

end EGApprox
