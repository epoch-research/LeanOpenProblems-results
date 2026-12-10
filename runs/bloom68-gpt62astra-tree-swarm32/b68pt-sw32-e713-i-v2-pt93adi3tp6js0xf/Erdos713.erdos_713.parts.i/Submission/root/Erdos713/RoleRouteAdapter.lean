import Submission.Erdos713.RoleRoute
import Submission.Erdos713.LinkSupport

/-! # Instantiate the controller-rerouting interface with real link certificates -/

namespace E713.RoleMate
open Finset SimpleGraph

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

open scoped Classical in
/-- The concrete `route` premise of the role scheduler for `supportList` marks. -/
theorem route_supportList {a z : V} {K q : ℕ} (S T U : Finset V) (e : LinkConfig G q a z)
    (hT : Disjoint e.supportList T) (hs : MateSafe G K S a z)
    (hfar : ∀ w ∈ S, ¬ G.Adj z w) (hK : S.card + T.card + U.card + 2*q ≤ K) :
    ∃ P : LinkConfig G (q-U.card) a z, Disjoint P.supportList (S∪T∪U) := by
  classical
  obtain ⟨P,hP⟩ := reroute_certificate G e S T U ((e.disjoint_supportList_iff _).mp hT) hs hfar hK
  exact ⟨P, (P.disjoint_supportList_iff _).mpr hP⟩

open scoped Classical in
/-- The concrete `safe`-exception budget used in `exists_rerouted_pick`. -/
theorem bad_mate_support_bound {K s : ℕ} (hf : LinkFree G s) (S : Finset V) (a : V) :
    ((G.neighborFinset a).filter fun z ↦ ¬MateSafe G K S a z).card ≤ S.card*(1+2*s*(K+1)) :=
  unsafe_mate_count G hf S a

end E713.RoleMate
