import Submission.Arc.SATPort
import Submission.SAT.Obstructions

/-! # Optional end-to-end corollary using the existing single-patch refutation

Not needed for the abstract angular results. No solver is called.
-/

open Set

namespace Arc.SATPort

/-- No five ambient closure labels can meet at one point in a dense-open
proper five-coloring of the plane. The coloring itself is a hypothesis. -/
theorem no_full_center (C : FiveColoring) (c : ℂ) : C.paletteAt c ≠ univ := by
  intro hc
  obtain ⟨θ, _, _, hcovers, hsep⟩ := exists_single C c isOpen_univ Set.univ_nonempty
  exact SAT.single_obstruction _ hcovers (single_rich_of_full_center C c θ hc) hsep

end Arc.SATPort
