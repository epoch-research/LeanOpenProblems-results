import Submission.HighRouter
import Submission.HighPhaseDefs

/-! # Local-routing oracle in an expanding core system -/

namespace Erdos184.Core.Setup
open EG.High
universe u w

theorem batchOracle {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {F R : Finset V} {r : ℕ} (s : Setup G F r) (c : s.ReservoirCert R)
    (hr : 64 ≤ r) (hm : Fintype.card V ≤ r^1001) :
    BatchOracle.{u,u,w} G s.label s.parts R r (RouterState r) := by
  intro I _ x y W t U ht hU hI hEnd hW hn hL
  obtain ⟨A, ha, hb, hc, hd, he, hf, hg⟩ :=
    exists_router_edge_pools s c x y W U hr hm ht hU hI hEnd hW hn hL
  refine ⟨A, ha, hb, hc, ?_, he, hf, hg⟩
  intro j v hv
  apply hd j v
  simpa only [feet, Finset.mem_biUnion, Sym2.mem_toFinset] using hv

end Erdos184.Core.Setup
