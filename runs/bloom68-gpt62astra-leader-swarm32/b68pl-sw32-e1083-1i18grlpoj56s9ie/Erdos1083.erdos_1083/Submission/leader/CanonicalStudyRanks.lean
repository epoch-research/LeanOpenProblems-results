import Submission.CanonicalFrameField
import Submission.MixedFrameField
import Submission.LocalCloudCharge

/-! # Three-dimensional motion specialization of a signed Cayley point bound -/

noncomputable section
open scoped Matrix
namespace Erdos1083.MotionMoment3
open Hilbert BaseSupport CloudCharge StudyPackets SphericalCoordinates PolynomialPackets
local notation "K₃" => CanonicalFrameField.F ℂ (CayleyCenter.Edge 3)
local notation "u₃" => CanonicalFrameField.u ℂ (CayleyCenter.Edge 3)
local notation "μ" => algebraMap ℂ K₃

/-- Supply the signed point-charge inequality at `d=3`, pivot zero, intrinsic `q=4`,
with unit regular/cap/size coefficients and any constant fee independent of the bag and the sign.
This gives both actual local-rank inputs with **visible degree exactly `D`**, not `4*D`. -/
theorem localRanks_of_canonicalPoint (fee : ℕ)
    (h : ∀ (sgn : K₃), sgn = 1 ∨ sgn = -1 → ∀ {Z : Type} (T : Finset Z)
      (a b : Z → Fin 3 → ℂ) {D : ℕ}, 0 < D → T.card ≤ 1 * D^3 →
      PointReg (K := K₃) T a b (4 * D) 1 → PointClip T a b D 1 →
      T.card ≤ fee * max 1 1 * imageHilbert (cloud fun i : T =>
        (μ ∘ b i) - (MixedFrameField.signedCayley (0 : Fin 3) sgn u₃) *ᵥ (μ ∘ a i)) D) :
    (∀ P : Finset Euclidean3, EuLocalRank P (Deltas (fun x : Euclidean3 => x.ofLp)) fee 1) ∧
    (∀ (P : Finset Euclidean4) (S : Frame 3), UnitCloud P → (∀ p ∈ P, S p 0 ≠ 0) →
      SphLocalRank P (Deltas (site S)) fee 1) := by
  have hp : LocalProjectionLaw K₃ ((algebraMap ℂ K₃).comp (algebraMap ℝ ℂ)) 0 u₃ fee 1 := by
    refine localProjectionLaw_of_pointCharge (algebraMap ℝ ℂ) (0 : Fin 3) u₃ fee ?_
    intro Z a b T D hd hmass hreg hclip sign
    let sgn : K₃ := if sign then -1 else 1
    have hs : sgn = 1 ∨ sgn = -1 := by cases sign <;> simp [sgn]
    simpa only [max_self,mul_one,MixedFrameField.signedCayley,sgn] using
      h sgn hs T a b hd (by simpa only [one_mul] using hmass) hreg hclip
  exact hp.both (CanonicalFrameField.uIndependent ℂ _)

end Erdos1083.MotionMoment3
