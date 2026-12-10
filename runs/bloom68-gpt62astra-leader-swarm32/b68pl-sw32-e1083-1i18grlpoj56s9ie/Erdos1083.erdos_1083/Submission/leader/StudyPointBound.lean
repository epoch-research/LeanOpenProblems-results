import Submission.CanonicalFrameField
import Submission.MixedFrameField
import Submission.CloudInputs
import Submission.BaseSupport

/-! # A signed point bound at the scale of a local three-dimensional motion packet -/

namespace Erdos1083.StudyPointBound
noncomputable section
open scoped Matrix
local notation "K₃" => CanonicalFrameField.F ℂ (CayleyCenter.Edge 3)
local notation "u₃" => CanonicalFrameField.u ℂ (CayleyCenter.Edge 3)
local notation "μ" => algebraMap ℂ K₃

/-- The intrinsic degree is `4D`, the visible degree is `D`, and the regular, clipping,
and mass coefficients are all one. Only the pivot at coordinate zero is required. -/
def Bounds (fee : ℕ) : Prop :=
  ∀ (sgn : K₃), sgn = 1 ∨ sgn = -1 → ∀ {Z : Type} (T : Finset Z)
    (a b : Z → Fin 3 → ℂ) {D : ℕ}, 0 < D → T.card ≤ 1 * D^3 →
    CloudCharge.PointReg (K := K₃) T a b (4 * D) 1 → CloudCharge.PointClip T a b D 1 →
    T.card ≤ fee * max 1 1 * Hilbert.imageHilbert (BaseSupport.cloud fun i : T =>
      (μ ∘ b i) - (MixedFrameField.signedCayley (0 : Fin 3) sgn u₃) *ᵥ (μ ∘ a i)) D

end
end Erdos1083.StudyPointBound
