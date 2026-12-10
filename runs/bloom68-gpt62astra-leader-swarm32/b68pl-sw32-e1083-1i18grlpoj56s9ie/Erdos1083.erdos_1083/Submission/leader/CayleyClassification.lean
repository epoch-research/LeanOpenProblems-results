import Submission.HighStationary
import Submission.ShiftedLowChart
import Submission.CanonicalFrameField

/-! # Classification of horizontal components for the actual signed Cayley frame -/
namespace Erdos1083.CayleyClassification
open MixedFrameField

/-- A prime above a projected wall is either finite over a light chart, or has the
maximal-null clipped type. The assertion is uniform over all owned labels. -/
theorem classifies {k E : Type} [Field k] [Field E] [Algebra k E] [IsAlgClosed k]
    [CharZero k] [CharZero E] {d : ℕ} (hd : 2 ≤ d) (t : Fin d) (sgn : E)
    (hs : sgn = 1 ∨ sgn = -1) (u : CayleyCenter.Edge d → E) (hu : AlgebraicIndependent k u)
    (c : Fin d → k) (D : ℕ) : CloudCharge.Classifies (signedCayley t sgn u) c D := by
  intro P hprime hwall J hP
  rcases lt_or_ge (Affine.dim E P) d with h|h
  · exact Or.inl (ShiftedLowChart.low_chart u hu t sgn hs c P h J hP D)
  · exact Or.inr (HighStationary.cloud_high hd t sgn hs u hu c D P h hwall J hP)

/-- The canonical parameter field and the very same fixed frame work for every shift,
weight, and determinant sign. No classification or field-theoretic hypotheses remain. -/
theorem canonical {d : ℕ} (hd : 2 ≤ d) (t : Fin d) (sgn : CanonicalFrameField.F ℂ (CayleyCenter.Edge d))
    (hs : sgn = 1 ∨ sgn = -1) (c : Fin d → ℂ) (D : ℕ) :
    CloudCharge.Classifies (signedCayley t sgn (CanonicalFrameField.u ℂ _)) c D :=
  classifies hd t sgn hs _ (CanonicalFrameField.uIndependent ℂ _) c D

end Erdos1083.CayleyClassification
