import Submission.ChainPaths
import Submission.PathPackingSteps

/-! # A bounded-endpoint linear path partition

Pair edges in two systems of ordered rows, one for each endpoint role. The
common two-coloring orients the edges, and consecutive blocks in a row link
an incoming edge to an outgoing edge. The ordering ensures that the linked
intervals strictly nest and do not revisit any vertex. Only the boundary
blocks contribute unmatched endpoints.
-/

namespace Erdos184
open SimpleGraph PathPacking

/-- Every finite simple graph has a partition into at most `2 * |V|` nontrivial
simple paths, with at most six path-end incidences at any vertex. -/
theorem path_packing {V : Type*} [Fintype V] (G : SimpleGraph V) :
    ∃ (n : ℕ) (p : Fin n → Piece G), n ≤ 2 * Fintype.card V ∧ PathPartition G p ∧
      ∀ v, EndLoad G p v ≤ 6 := by
  classical
  obtain ⟨L⟩ := layout_exists G
  obtain ⟨c,ok⟩ := Rows.color_two L.rows
  exact chain_paths G (source L.site c) (target L.site c) (L.oriented_edge c) (Next L.rows c)
    (fun h h' ↦ uniq_next L.rows c ok h h') (fun h h' ↦ uniq_prev L.rows c ok h h')
    L.width (fun h ↦ (L.inward c h).1) (fun h ↦ connects L.rows c h) L.interval
    (L.source_mem c) (L.target_mem c) (fun h ↦ (L.inward c h).2)
    (start_bound L.rows c ok) (end_bound L.rows c ok)

end Erdos184
