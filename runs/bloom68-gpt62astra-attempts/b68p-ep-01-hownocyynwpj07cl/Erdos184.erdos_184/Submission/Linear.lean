import Submission.Bip
import Submission.Path
import Submission.Rot
import Submission.Block
import Submission.Pool
import Submission.Route
import Submission.Weight

/-!
# A linear cycle-and-edge decomposition

We work with edge sets on finitely many labels in `ℕ`. `Sol E m` certifies a
partition of `E` into at most `m` single edges and simple cycles.

* In a bipartite graph, correct parity with at most one edge per vertex on
  average. Pair sorted neighbors of each vertex, orient the resulting circuits,
  and shift the pairings to bound the total number of two-step descents. Extracting
  a simple cycle needs at most one new descent, but uses at least two: one on
  each side of the bipartition. This gives `bip_two`.
* `path_pack_six` partitions arbitrary edge sets into simple paths, with at
  most six path ends per vertex. Its transitions go to a strictly nested edge
  interval, so a path cannot return to any vertex.
* Rotating a longest path gives a set of reachable ends `R` whose closed
  neighborhood `U` lies on one cycle and has size at most `3 * R.card`.
  The induction in `weighted_bound` pays for a heavy such cycle by a drop in
  the summable degree potential. Otherwise a positive fraction `T` of `U`
  consists of high-degree vertices whose entire neighborhoods are in `U`.
* In the latter case a maximum cut and double counting give blocks in `T` with
  large codegrees in a disjoint reservoir. A bounded-degree pool on pairs of
  blocks and simultaneous rounding of its incidence loads give a large set
  `I` with enough supply edges outside `I`. Paths partitioning the edges on `I`
  are closed by lifting their loop-erased block itineraries through these edges
  and the reservoir. The remaining edges incident to `I` form a bipartite cut.
  The cost is linear in `I.card`, and the exhausted vertices can be deleted.
-/

namespace EG184

/-- The high-degree alternative exhausts a whole set at cost linear in its order. -/
private theorem dense_step : ∃ K C : ℕ, DenseStep K C := by
  obtain ⟨K₁, hb⟩ := get_blocks
  obtain ⟨K₂, hs⟩ := get_supplies 6
  obtain ⟨K₃, C, hr⟩ := route_dense 2 6 bip_two path_pack_six
  refine ⟨K₁ + K₂ + K₃, C, ?_⟩
  intro E U T k hk hu hTU ht hn hd hl
  obtain ⟨B⟩ := hb E U T k (by omega) hu hTU ht hn hd hl
  obtain ⟨P⟩ := hs E U B.S B.f k (by omega) hu (B.subT.trans hTU) B.large B.range hl
  exact hr E U T k (by omega) hu hTU hn hl B P

/-- Uniform edge-partition bound, independent of the labelling or order. -/
theorem uniform_sol : ∃ c : ℕ, ∀ (E : Edges) (W : Finset ℕ), On E W → Sol E (c * W.card) := by
  obtain ⟨K,C,h⟩ := dense_step
  exact weighted_bound rotation_witness h

end EG184
