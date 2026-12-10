import Submission.PathAugment
import Submission.PathBounds
import Submission.PathRotation
import Submission.PathSchedule

/-! # A path decomposition with linear size and bounded endpoint load -/
namespace E184

/-- A simple graph has an edge partition into at most twice as many simple paths as
vertices. At most five incidences of path endpoints occur at any vertex. -/
theorem exists_bounded_paths {v : Nodes} {e : Edges} (hg : IsGraph v e) :
    ∃ ps : List (List ℕ), Tiles (ps.map pedges) e ∧
      (∀ p ∈ ps, PathIn e p ∧ ∀ a ∈ p, a ∈ v) ∧ ps.length ≤ 2 * v.card ∧
      ∀ a : ℕ, hload ps a + tload ps a ≤ 5 :=
  paths_of_bundle (pathBundle_of_move (pathMove_of_pathRotate pathRotate) hg)

end E184
