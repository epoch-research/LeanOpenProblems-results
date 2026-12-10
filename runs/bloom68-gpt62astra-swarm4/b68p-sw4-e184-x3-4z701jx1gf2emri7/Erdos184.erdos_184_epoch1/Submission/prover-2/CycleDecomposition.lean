import Submission.Bridge
import Submission.DenseConclude
import Submission.PorterBuild
import Submission.PortSketch
import Submission.MixedPass
import Submission.LocalReduction

/-!
# Linear cycle-and-edge decompositions

The bound below is uniform in both the finite set of vertex labels and its edge set.
`Bridge` turns it into the corresponding statement for an arbitrary finite simple graph.

* The induction parameter (`Outer`) is a bound on the number of edges per vertex, not the
  order of the graph. In a step we take long cycles outright, then use the bounded circumference
  of the remainder to partition its edges into small regions. The DFS construction duplicates
  only a small fraction of the vertices. A summable part of the linear budget pays for these
  duplications and for the long cycles.
* In a region, sparse cuts separate internally expanding vertex sets (`CoreExtraction`).
  If these account for too few vertices, only their internal graphs are solved and their
  cost is charged to the small error budget for this rank. Otherwise, `Enrich` attaches
  vertices with many neighbors in a single expanding set while their number justifies it.
  The attached sets are disjoint, and controlled loss of expansion suffices through all rounds.
* For the remaining sparse links, the compression theorem (`PorterBuild`) retains heavily
  used vertices and supplies a virtual vertex for each expanding set. It pairs links into
  excursions; the odd unpaired links are represented without multiplicities in a simple
  quotient graph. Given *any* partition of that quotient, its cycles lift one for one:
  a simple cycle visits a given virtual vertex at most once. Short connecting paths in the
  expanding sets also close batches of excursions. The cost is linear in the vertices saved
  by compression, rather than linear in all vertices at each rank.
* The dense solver (`DenseConclude`) handles a union of disjoint expanding sets and arbitrary
  edges between them. It partitions a large set of these edges into simple paths of bounded
  total endpoint load. A helper color absent from the path and reserved edges between classes
  allow a return path, with disjointness from the original path. Sparse links left in this
  pass are handled by the same compression theorem. Within one expanding class a sparse
  reservoir supplies return paths; the unused reservoir is hereditarily sparse and has
  a linear decomposition by the DFS circumference estimate.

These operations give a reduction of each region to a graph at the preceding rank
(`LocalReduction`). The estimates in `Outer` sum the piece counts with a bounded price
per vertex. In particular, no solution of the original conjecture is an input to any of
these reductions.
-/

namespace E184

/-- The cycle-or-single-edge partition bound for finite, naturally labelled graphs. -/
theorem uniform_cycle_edge_bound :
    ∃ C : ℕ, ∀ (v : Nodes) (e : Edges), IsGraph v e → HasParts e (C * v.card) := by
  have ports : PorterSolver := porterSolver_of_sketch (portSketch_of_mixed mixedPass)
  exact uniform_bound_of_rank_reduction bounded_circumference_splitter
    (rankLocalReduction_of_porter_dense ports (denseSolver_of_porter ports))

end E184
