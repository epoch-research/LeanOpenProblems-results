import Submission.SemiSchema
import Submission.PortAllocate

/-! Adapt the geometric router to the single-request oracle used by the port allocator. -/

namespace EG184

open SimpleGraph

/-- A route in `G \ W` is a route in `G` whose edges avoid `W`. -/
theorem portOracle_of_router {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {B : Finset V} {σ : V → Finset V} {r : ℕ}
    (h : Erdos184.Semi.Router G B σ r) : PortOracle r G B σ := by
  classical
  intro u hu v hv huv hσ Z W _ _ hZ hW hWu hWv hdeg
  obtain ⟨p, hp, hlo, hhi, hs⟩ := h u v hu hv huv hσ Z W hZ hW hWu hWv hdeg
  have incl : G \ W ≤ G := sdiff_le
  refine ⟨p.mapLe incl, ?_⟩
  simp only [Walk.isPath_mapLe, Walk.length_mapLe, Walk.edges_mapLe_eq_edges,
    Walk.support_mapLe_eq_support]
  refine ⟨hp, hlo, hhi, Finset.disjoint_left.mpr ?_, hs⟩
  intro e he heW
  have heDiff := p.edges_subset_edgeSet (List.mem_toFinset.mp he)
  rw [edgeSet_sdiff] at heDiff
  exact heDiff.2 (mem_edgeFinset.mp heW)

end EG184
