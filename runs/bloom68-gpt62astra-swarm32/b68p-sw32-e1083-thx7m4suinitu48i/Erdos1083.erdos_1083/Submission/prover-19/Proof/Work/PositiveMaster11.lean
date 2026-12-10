import Submission.Proof.Work.JointCalls19
import Submission.Proof.Work.NativeInitial22
import Submission.Proof.Work.PositiveScreenRank11

/-! # The native positive-order descent as a field of the joint induction -/
namespace Erdos1083.PositiveMaster11
open PolarJoint19 PolarClaims5 PolarForest32 FoldedForest PositiveScreenFold11

/-- No exterior same-scale price is needed: genuine fresh resection is a smaller raw
node on its two newly certified supports. -/
abbrev NoExit {a b : ℕ} (F : Family a b) : SourceMask F := fun _ _ _ => False

theorem noExit_paid {a b : ℕ} (F : Family a b) (ε : ℝ) : Affordable F ε (NoExit F) := by
  intro d η hη
  exact ⟨0,0,le_rfl,fun _ _ _ _ h => h.elim⟩

/-- The quantifiers and the Gate are those *before* the strict-leaf bill. -/
abbrev Licensed := ∀ {d e f L : ℕ} {ε : ℝ}, 2 ≤ d-e → 2 ≤ d-f → 0 < e → 2 ≤ L →
  0 < ε → SplitGate d e f → Geometry (NativeRaw11.Mask d e f L)
    (NoExit (splitFamily RealCanon d e f L)) ε

/-- Use the actual four-kind root and the two-pass cutter inside the original dirty bill.
`PositiveSplit` is already oriented, so it needs no extra symmetry of bills or heads. -/
theorem of_licensed (geo : Licensed) : PositiveSplit := by
  intro d e f _ _ he hf ep calls L hL ε hp bill
  exact split_of_geometry he hf hp (geo he hf ep hL hp calls) (noExit_paid _ _) bill (NativeInitial22.initial he hf)

end Erdos1083.PositiveMaster11
