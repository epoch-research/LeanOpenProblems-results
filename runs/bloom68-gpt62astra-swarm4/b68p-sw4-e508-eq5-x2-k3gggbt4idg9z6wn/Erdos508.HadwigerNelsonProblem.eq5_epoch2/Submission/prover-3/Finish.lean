import Submission.Ordinary
import Submission.HN.Endpoint
import Submission.HNLocal.Forest
import Submission.SelectorAdapter
import Submission.Sel.Selector

/-!
The local and global obstructions use the same graph: two distinct colors are
adjacent at `p` if their summed unit-circle averages are arbitrarily small on
a positive-area subset of every neighborhood of `p`. The selector obstruction
rules out alternating two-color lists, making that graph a forest. The global
argument rules out such a forest at every point for a five-coloring.
-/
namespace Erdos508

private theorem localFiveForest : HN.LocalFiveForest := by
  intro C hm hd hi hcov p
  let hC : HNLocal.Core C := ⟨hm, fun i _ hx _ hy ↦ hi i hx hy, hcov, fun _ _ hij ↦ hd hij⟩
  have obs : HNLocal.Adapter.Obstruction := by
    intro A hA hf N hN c
    exact HNSel.selector_obstruction A hA hf hN c
  have hagree : HNLocal.graph C p = HN.availGraph (HN.circleWeight C) p := by
    apply SimpleGraph.ext
    rfl
  rw [← hagree]
  exact HNLocal.forest hC (HNLocal.Adapter.noAlt_of_selector obs hC) p

/-- An arbitrary (possibly nonmeasurable) proper coloring would yield low-defect
Borel colorings. With five colors those contradict the local forest theorem. -/
theorem plane_chromatic_greater_than_five :
    5 < (SimpleGraph.UnitDistancePlaneGraph Set.univ).chromaticNumber := by
  apply lt_of_not_ge
  intro h
  exact HN.not_approx_of_local_forest localFiveForest
    (HNMean.Grid.approximate_of_chromatic_le (k := 5) h)

end Erdos508
