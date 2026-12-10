import Submission.RouteInit
import Submission.BoundPaths

/-! # Bounded path partitions of finite graphs -/

universe u

namespace EGPaths

open Classical in
/-- Every finite graph admits a path partition with at most four paths starting and
at most four paths ending at each vertex, and at most `4 * Fintype.card V` paths in total. -/
theorem exists_bounded_paths {V : Type u} [Fintype V] (G : SimpleGraph V) :
    ∃ (I : Type u) (_ : Fintype I) (P : PathSystem G I),
      (∀ v, (Finset.univ.filter (fun i ↦ P.src i = v)).card ≤ 4 ∧
            (Finset.univ.filter (fun i ↦ P.dst i = v)).card ≤ 4) ∧
        Fintype.card I ≤ 4 * Fintype.card V := by
  refine bounded_paths_of_local_route ?_ G
  intro W _ _ G he
  obtain ⟨R,h⟩ := EGBip.exists_route_local G he
  exact ⟨R, fun e he e' he' hh ↦ h e e' he he' hh⟩

end EGPaths
