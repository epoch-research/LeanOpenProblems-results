import Submission.Link
import Submission.ReturnLoad
import Submission.ReturnWalk

/-! Link the within-label joins simultaneously, then traverse each request's
joins and assigned bridges in blueprint order. -/

namespace EG
open ReturnConstruction

/-- A blueprint gives edge-disjoint return walks meeting `A` only at the
request endpoints and using no edge internal to `A`. -/
theorem returns {V I : Type*} [Fintype V] [Fintype I] {G : SimpleGraph V} {W S : Finset V}
    {k : ℕ} {R : Routers G W S k} {B : Bridges R} (P : Requests B I) (D : Blueprint B P.a P.b)
    (hk : Scale k S.card) (hW : W.card ≤ 3*S.card) : Nonempty (Returns G B.A P.a P.b) := by
  classical
  obtain ⟨L⟩ := link R hk hW (src D) (dst D) (src_mem P D) (dst_mem P D)
    (same_label D) (node_count P D hk) (node_load P D hk)
  exact assemble P D L

end EG
