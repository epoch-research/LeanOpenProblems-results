import Submission.Proof.Work.WittFinish5
import Submission.Proof.Work.WittPrecharge24

/-! Bind the singular precharge from `WittSector24` to the bare-Witt root accounting. -/
namespace Erdos1083.WittFinish5
open PolarClaims5

/-- The removed-price callback of `bareStep` uses only lower blue budgets at the given loss. -/
theorem removed_price24 {a b : ℕ} {ε : ℝ} (ha : 2 ≤ a) (_hab : a ≤ b) (hε : 0 < ε)
    (lower : ∀ b' : ℕ, a ≤ b' → b' < b → TermClaim RealCanon .witt a b' 0 0 ε) :
    RemovedPrice a b ε :=
  WittSector24.removed_price ha hε.le lower

example (a b : ℕ) (ε : ℝ) : WittPrecharge24.RemovedPrice a b ε = RemovedPrice a b ε := rfl

example {a b : ℕ} {ε : ℝ} (ha : 2 ≤ a) (hε : 0 < ε) (calls : PolarJoint19.BareCalls .witt a b) :
    RemovedPrice a b ε :=
  WittPrecharge24.removed_price_of_lowerBlue ha hε calls.lowerBlue

/-- Only the nonsingular roots and matrix-mask bill remain as inputs to the bare step. -/
theorem bareStep24
    (nonsingular : ∀ {a b : ℕ}, 2 ≤ a → a ≤ b → NonsingularRoots a b)
    (paid : ∀ {a b : ℕ} {ε : ℝ}, 2 ≤ a → a ≤ b → 0 < ε → PolarForest32.DirtyBill (Fam a b) ε →
      FoldedForest.Affordable (Fam a b) ε (WittFrame5.MatrixMask (Fam a b))) :
    PolarJoint19.BareStep .witt :=
  bareStep nonsingular removed_price24 paid

end Erdos1083.WittFinish5
