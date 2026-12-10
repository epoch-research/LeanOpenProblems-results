import Submission.Erdos713.NativeGrouped
import Submission.Erdos713.RoleRouteAdapter

/-! # Simultaneous routed embedding from the native analytic certificate -/

namespace E713.NativeData
open Finset PPath RoleMate
open scoped Classical

/-- A rich graph with the finite path and link margins in `NativeData` contains the entire
forbidden graph, including the tester and role books. -/
theorem contained {F : Pattern} {k t : ℕ} {V W : Type*} [Fintype V] [Nonempty V] [Fintype W]
    {ι : V ↪ W} {G : SimpleGraph W} (B : NativeData F k t ι G) :
    (F.graph k t).IsContained G := by
  classical
  apply B.contained_of_book_rules (grouped_book_compiler F k t B.q G) (fun x S z ↦ MateSafe G B.K S (ι x) z)
  · intro x S
    exact bad_mate_support_bound G B.free S (ι x)
  · intro x z S T U e
    exact route_supportList G S T U e

end E713.NativeData
