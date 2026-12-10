import Submission.D25.ForestCurr25
import Submission.D25.GridStokes25

/-! Currents on arbitrarily fine square meshes of a compact metric chart. -/

namespace Defect25

open SimpleGraph FC25

variable {X W : Type*} [MetricSpace X] [Fintype W]

/-- If every parameter ball used by a mesh edge is small, a nonzero entry of its
current has a nearby graph-edge witness. The location of each mesh vertex is `loc`. -/
structure Mesh (G : X → SimpleGraph W) (B : Set X) (r : ℝ) where
  n : ℕ
  loc : ℕ → ℕ → X
  H : ℕ → ℕ → Current W
  V : ℕ → ℕ → Current W
  nearH : ∀ i < n, ∀ j ≤ n, dist (loc i j) (loc (i+1) j) < r
  nearV : ∀ i ≤ n, ∀ j < n, dist (loc i j) (loc i (j+1)) < r
  edgeH : ∀ i < n, ∀ j ≤ n, ∀ a b, H i j a b ≠ 0 → ∃ z, (G z).Adj a b ∧ dist z (loc i j) < r
  edgeV : ∀ i ≤ n, ∀ j < n, ∀ a b, V i j a b ≠ 0 → ∃ z, (G z).Adj a b ∧ dist z (loc i j) < r
  perimH : ∀ i ≤ n, loc i 0 ∈ B ∧ loc i n ∈ B
  perimV : ∀ j ≤ n, loc 0 j ∈ B ∧ loc n j ∈ B
  skew : ∀ i < n, ∀ j < n, Antisymmetric (GS25.curl H V i j)
  closed : ∀ i < n, ∀ j < n, ∀ a, divergence (GS25.curl H V i j) a = 0
  outgoing : GS25.boundary n H V ≠ 0

end Defect25
