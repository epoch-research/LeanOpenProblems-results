import Submission.Core
import Submission.ReserveSelect
import Submission.ReserveBill
import Submission.ReserveHitting
import Submission.ReserveGroups

/-!
# A reserve with a bounded uniform repair bill

The selected edges are actual edges of the given valid bag. The degree guarantee
is deterministic, and the bill applies to every subgraph of the *same* reserve,
including the graph left after arbitrary later edge use. The only graph division
used is the proved `EG.bag_division`.
-/

namespace EG

/-- Strong form with a grid-free witness and an explicit universal integer coefficient. -/
theorem reserve {S : VS} {E : ES} {d : ℝ} (hd : 0 ≤ d) (hv : Valid S E)
    (hs : (S.card : ℝ) ≤ 2*d^(1.02 : ℝ)) :
    ∃ R ⊆ E, GridFree 512 R ∧
      (∀ x, d/2 ≤ deg E x → d^(0.99 : ℝ)/10 ≤ deg R x) ∧
      ∀ J ⊆ R, cost J ≤ Reserve.billConstant 512 * S.card := by
  obtain ⟨R, hR, grid, high⟩ := Reserve.select512 hd hv hs
  exact ⟨R, hR, grid, high, fun J hJ ↦ Reserve.gridFree_cost (by decide)
    (Thin.validSub hv (hJ.trans hR)) (grid.mono hJ)⟩

/-- The coefficient is chosen before the scale, bag, reserve, and unused subgraph. -/
theorem bounded_uniform_repair :
    ∃ A : ℕ, 0 < A ∧ ∀ (d : ℝ), 0 ≤ d → ∀ (S : VS) (E : ES), Valid S E →
      (S.card : ℝ) ≤ 2*d^(1.02 : ℝ) → ∃ R ⊆ E,
      (∀ x, d/2 ≤ deg E x → d^(0.99 : ℝ)/10 ≤ deg R x) ∧
      ∀ J ⊆ R, cost J ≤ A*S.card := by
  refine ⟨Reserve.billConstant 512, Reserve.billConstant_pos (by decide : 0 < 512), ?_⟩
  intro d hd S E hv hs
  obtain ⟨R, hR, _, high, bill⟩ := reserve hd hv hs
  exact ⟨R, hR, high, bill⟩

end EG
