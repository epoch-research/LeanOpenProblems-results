import Submission.OrderedGraph
import Submission.Cost

/-! # A uniform bipartite decomposition bound -/

namespace Erdos184

universe u

/-- The even bipartite part needs at most one cycle per ambient vertex;
restoring the edges removed to correct parities costs at most as much again. -/
theorem bipartite_bound_two : BipartiteBound.{u} 2 := by
  classical
  intro V _ G hG
  obtain ⟨c⟩ := hG
  apply cost_le.mpr
  apply lift_even_bound 1 G
  intro H hle heven
  obtain ⟨A, hcycle, hdec, hcard⟩ := OrderedTransitions.eulerian_bipartite H heven
    (fun v ↦ finTwoEquiv (c v))
    (fun {_ _} h ↦ Bool.eq_not_of_ne (finTwoEquiv.injective.ne (c.valid (hle h)).symm))
  exact ⟨A, fun J hJ ↦ (atomic_iff J).mpr (.inl (hcycle J hJ)), hdec, by simpa using hcard⟩

end Erdos184
