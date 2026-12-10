import Submission.PocketTest
import Submission.PairedLabels

/-! # Exclusion of sparse pinned components on their original ordinary rosters -/

namespace Erdos104.PocketTest

/-- Exclude sparse pinned components on their original ordinary roster. -/
theorem of_bankBan (law : ∀ d R, 0 < d → ∃ B, CurveDiagram.BankBan d R B) : Law := by
  intro d Q hd
  obtain ⟨K, _, H⟩ := CurveDiagram.labeled_ban law d Q hd
  refine ⟨K, ?_⟩
  intro R V _ _ _ idx edges U n A σ _ _ q _ inc F i₀ i₁ j₁ t v
    hit mark pair pinned moving owns box room
  exact H A (pair.toLabeled A.localSlot hit mark pinned moving) (GenericSnap.point q)
    (Fintype.card σ * Q) box le_rfl owns room

end Erdos104.PocketTest
