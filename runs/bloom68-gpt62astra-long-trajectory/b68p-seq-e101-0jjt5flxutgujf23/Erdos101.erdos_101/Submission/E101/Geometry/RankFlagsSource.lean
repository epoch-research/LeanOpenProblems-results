import Submission.E101.Geometry.RankFlags
import Submission.E101.Extract.RankTreeCover

/-!
# Dyadic rank-source interface to the physical arity bill

The core arity estimate in `RankFlags` does not depend on dyadic alignment.
Here the source uses the existing `RankLocal.Chart`, the `RankTree` quarter
and a Jensen upper mean on the selected top. The flag tariff and the row
locations use *exactly* the chart's `o` (e.g. `(1,1)`). No hypothesis that
padding itself supplies physical wires, or that the bill on a unit cell is
bounded by the top mean.
-/

namespace E101.RankTree
noncomputable section
open RankBill RankFlags

/-- The actual quarter used by `harvest_of_top` has a full side's buffer. -/
theorem quarter_flagMargin (l : ℕ) (a : Addr) :
    Margin (Node.quarter l a).rect (top l a).rect (2^l) := by
  constructor <;>
    simp only [Node.quarter,Node.rect,Rect.square,Node.x,Node.y,Node.side,pow_add,add_mul] <;>
    ring_nf <;> omega

/-- Every finite subcollection of true rows from the quarter, for instance
one representative per selected leaf. The conclusion is about the actual
wire alphabet of `D.rankCrop rows`. -/
theorem rankCrop_arity_of_top_mean {W R : Type*} [Fintype W] {D : FourDiagram W R} (G : RankLocal.Chart)
    (I : G.A.InDiagram D) (J : G.B.InDiagram D) (rows : Finset R) {l : ℕ} {a : Addr}
    (extent : (top l a).rect.xHi ≤ G.o.1+G.n ∧ (top l a).rect.yHi ≤ G.o.2+G.m)
    (loc : ∀ r ∈ rows, G.o + G.A.knotAddress G.B (D.pos r) ∈ (Node.quarter l a).cells)
    {U : ℝ} {tariff : Addr → ℝ}
    (dom : ∀ p ∈ (top l a).cells, (D.flagBill G.A G.B G.o p : ℝ) ≤ tariff p)
    (topMean : Jensen.mean (top l a).cells tariff ≤ U/2) :
    ((D.witnessWires rows).card : ℝ) ≤ 64 * U * (2:ℝ)^l := by
  let H := top l a
  have area : (H.cells.card : ℝ) = (4*((2^l : ℕ) : ℝ))^2 := by
    rw [Node.card_cells]
    change (((2^(l+2))^2 : ℕ) : ℝ) = _
    push_cast; rw [pow_add]; ring
  have budget : H.rect.mass tariff ≤ U/2 * (4*((2^l : ℕ) : ℝ))^2 := by
    rw [← area,mul_comm (U/2)]
    exact (Jensen.card_mul_mean H.cells tariff).symm.le.trans
      (mul_le_mul_of_nonneg_left topMean (Nat.cast_nonneg _))
  have h := FourDiagram.rankCrop_arity_of_budget I J G.ab rows (Nat.two_pow_pos l)
    (quarter_flagMargin l a) extent (fun r hr => Rect.cells_subset_vertices _ (loc r hr)) dom budget
  push_cast at h
  linarith only [h]

end
end E101.RankTree
