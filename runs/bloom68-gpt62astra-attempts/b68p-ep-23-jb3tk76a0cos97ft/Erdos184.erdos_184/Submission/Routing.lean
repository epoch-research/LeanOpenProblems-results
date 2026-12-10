import Submission.Routing.Shadow
import Submission.Routing.Lift

/-! Deferred-pool routing: the exceptional edge set hits the small class
pairs, while the large pairs supply the steps of a bounded bulk connector. -/

namespace EG
open Routing Finset

/-- Binned port classes have a deferred routing layout. The lower order
bound is included to match the common scale assumptions; routing needs only
the upper order bound. -/
theorem exists_layout {V : Type*} [Fintype V] {G : SimpleGraph V} {A : Finset V} {m : ℕ}
    (T : Classes G A m) (hm : 1024 ≤ m) (_hlo : m^1000000 ≤ Fintype.card V)
    (hhi : Fintype.card V ≤ m^1000001) : Nonempty (Layout T) := by
  classical
  let P : Pool T := ⟨fun i j => (store_exists T hm i j).some⟩
  refine ⟨{ S := P.S, H := P.H, smallS := P.smallS hm, smallH := P.smallH hm,
            lowH := fun _ hx => P.lowH hx, incl_bin := P.incl_bin, route := ?_ }⟩
  intro p hp x hxp y hyp hx hy hne
  exact P.connect hm hhi hx hy hne (P.primary_reach p hp hxp hyp
    (mem_sdiff.mp hx).1 (mem_sdiff.mp hy).1)

end EG
