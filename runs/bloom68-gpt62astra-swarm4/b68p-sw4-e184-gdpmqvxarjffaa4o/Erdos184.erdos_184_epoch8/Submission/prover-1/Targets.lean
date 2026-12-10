import Submission.DenseBoundary
import Submission.RouteBatch

/-! Finite reduction statements used to assemble the dense step. -/
namespace EG
open SimpleGraph
universe u

/-- The part of the sparse boundary already paid for by first-phase routing. -/
structure FirstBoundary {V : Type u} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (B : DenseBoundary.Setup G) (z : ℕ) where
  F : Finset V
  port : V → V
  leaves : F ⊆ B.Y
  ports : ∀ y ∈ F, port y ∈ B.N y
  paired : Multiset (Sym2 V)
  exact_edges : paired + F.val.map (fun y ↦ s(y, port y)) = B.bedges.val
  used : Finset (Sym2 V)
  inside : used ⊆ CoreLadder.inducedEdges G B.X
  degree_le : ∀ v, RouteBatch.edgeDegree used v ≤ 2 * (B.S.card / z^15) + B.R
  partition : Part (paired + used.val) (100 * B.X.card)

/-- Route the paired boundary ears, independently of the recursive calls. -/
def FirstStep : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (B : DenseBoundary.Setup G) (z : ℕ) (P : Finpartition B.X),
    10000 ≤ z → z^200 ≤ B.S.card → B.R = B.S.card / z^25 →
    CoreLadder.Ladder G B.S 1001 CoreLadder.comparisonConstant z B.X B.D →
    P.parts.card ≤ 2*z → (∀ C ∈ P.parts, B.S.card ≤ 2*z*C.card) →
    (∀ C ∈ P.parts, CutDense G C (1/(2*z:ℝ))) → Nonempty (FirstBoundary B z)

end EG
