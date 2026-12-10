import Submission.AngularFieldRank
import Submission.RadialForms

/-! # Physical unit interpolation on a real Euclidean three-space pin row

This is the real-base Euclidean specialization of `PhysicalRadialMarginal.euclidean_row`.
It refers to the true affine chart and marginal, not a rank or retained-edge assertion.
-/

namespace Erdos1083.EuclideanThreeRows
open MvPolynomial Finset
open scoped EuclideanGeometry
attribute [local instance low] Classical.propDecidable

/-- The row interpolation theorem at the identity field map. The `Q`-cap here counts
endpoint labels, exactly as in `RadialScope.Typical.zeros`. Tags `ι` can repeat endpoints. -/
def UnitRowInterpolation : Prop :=
  ∀ {ι : Type} {Q : Finset (ℝ^3)} (p : ℝ^3) {B : ℕ},
    (∀ f : MvPolynomial (Fin 2) ℝ, f ≠ 0 →
      (Q.filter fun x ↦ (x-p) 0 ≠ 0 ∧ eval (RadialForms.affineDir (x-p).ofLp) f = 0).card ≤
        B*f.totalDegree) →
    ∀ q : ι → ℝ^3, (∀ i, q i ∈ Q) → (∀ i, (q i-p) 0 ≠ 0) →
      AngularFieldRank.Marginal (fun i ↦ (‖q i-p‖⁻¹ • (q i-p)).ofLp) (16*(B+1)+1)

end Erdos1083.EuclideanThreeRows
