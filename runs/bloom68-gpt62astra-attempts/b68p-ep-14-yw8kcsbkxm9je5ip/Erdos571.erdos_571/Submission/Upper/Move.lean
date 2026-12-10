import Submission.Upper.MoveRoles
import Submission.Upper.MoveEdges

/-! # Concrete marking moves

An unmarked interval with marked outside neighbors admits a move for any
subset of its hubs; no connectedness hypothesis on that subset is used.
`hasMoves` supplies such an interval in every proper state. -/

namespace Erdos571.Hub.Mark
open Finset
variable {h k : ℕ} {a : Hubs h → ℕ}

namespace Transition

/-- Coordinates for simultaneously marking `C` in the gap `B`. -/
def Gap.move {M C : Finset (Hubs h)} {B : Interval h} {lab : Root a → Role a k}
    (g : Gap M B) (hk : 2 ≤ k) (sub : C ⊆ B.inside) (L : Legal M lab) : Move M C B hk lab where
  newLab := updateLab B hk C lab
  legal := update_legal g sub L
  coord := coord B hk C lab
  inj := coord_inj g sub L
  anchor := coord_anchor
  old := coord_old g sub
  freeze := coord_freeze g sub L
  free := coord_free g sub
  edges := coord_edges g sub

end Transition

/-- All path-of-hubs templates, with arbitrary terminal counts and `2 ≤ k`,
have the geometric moves of the marking interface. -/
theorem hasMoves (a : Hubs h → ℕ) (hk : 2 ≤ k) : HasMoves a hk := by
  intro M lab L hproper
  obtain ⟨B,g⟩ := Transition.exists_gap M hproper
  exact ⟨B,g.apart,fun _ sub _ ↦ ⟨g.move hk sub L⟩⟩

end Erdos571.Hub.Mark
