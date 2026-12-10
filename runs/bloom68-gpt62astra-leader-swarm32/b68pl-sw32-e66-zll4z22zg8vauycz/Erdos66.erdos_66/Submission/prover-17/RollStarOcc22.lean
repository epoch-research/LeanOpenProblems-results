import Submission.RollStarSheet22
import Submission.RemoteKeys17
import Submission.StageKeys13

/-! # Occupancy of the two key neighborhoods for ordered epochs -/

namespace Erdos66.Roll.Star22
open Finset

/-- The two support estimates for a sheet hold whenever its epochs are ordered. -/
theorem occupancy_of_le (M : Model) (hl : Monotone M.left) {r s : ℕ} (hrs : r ≤ s) :
    Occupancy M r s := by
  classical
  have hroute : (routeConst M r s : ℝ) = 4 * Remote17.highLoss M r s := by
    simp [routeConst, Remote17.highLoss]
  intro n keep E hE
  constructor
  · intro j
    rw [hroute]
    exact Remote17.old_keys_card_epoch M hl hrs E keep hE j
  · intro i
    have hanti : E ⊆ antidiagonal n := fun _ he => (mem_filter.mp (hE he)).1
    exact M.newKeys_card hl hrs E i hanti

end Erdos66.Roll.Star22
