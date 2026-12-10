import Submission.CanonicalFrameField
import Submission.MixedFrameField
import Submission.CloudInputs
import Submission.BaseSupport

/-! # Rank and wall bounds in the positive canonical frame

This is the common interface of the generic-frame estimates and the physical
rows. Tags may repeat, and no finiteness assumption is imposed on their ambient
type. We need only one coordinate pivot, only one of the two signs of the
frame, and the actual (unscaled) projected directions.
-/
noncomputable section
namespace Erdos1083.PositiveFrameBounds
open scoped Matrix
open Hilbert BaseSupport CloudCharge MvPolynomial

abbrev F (d : ℕ) := CanonicalFrameField.F ℂ (CayleyCenter.Edge d)

/-- The same orthogonal frame is used on every finite subbag, in both tests. -/
abbrev frame (m : ℕ) := MixedFrameField.signedCayley (0 : Fin (m+1)) (1 : F (m+1))
  (CanonicalFrameField.u ℂ (CayleyCenter.Edge (m+1)))

abbrev project {m : ℕ} (a b : Fin (m+1) → ℂ) :=
  (algebraMap ℂ (F (m+1)) ∘ b) - frame m *ᵥ (algebraMap ℂ (F (m+1)) ∘ a)

abbrev ray {m : ℕ} (u : Fin (m+1) ⊕ Fin (m+1) → ℂ) := project (u ∘ Sum.inr) (u ∘ Sum.inl)

abbrev onRay {m : ℕ} (v : Fin (m+1) → F (m+1)) :
    MvPolynomial (Fin (m+1)) (F (m+1)) →ₐ[F (m+1)] Polynomial (F (m+1)) :=
  aeval fun i => Polynomial.C (v i) * Polynomial.X

/-- Only the unit occupancy and size coefficients are needed for the point
bound; in the entire-ray bound the physical fiber coefficient `c` is retained. -/
structure Bounds (ι : Type*) (m q fee : ℕ) : Prop where
  point : ∀ (E : Finset ι) (a b : ι → Fin (m+1) → ℂ) {s D : ℕ}, 0 < D → s ≤ q*D →
    E.card ≤ D^(m+1) → PointReg (K := F (m+1)) E a b s 1 → PointClip E a b D 1 →
    E.card ≤ fee * imageHilbert (cloud fun i : E => project (a i) (b i)) D
  rays : ∀ (E : Finset ι) (u : ι → Fin (m+1) ⊕ Fin (m+1) → ℂ) {s c D : ℕ},
    0 < D → s ≤ q*D → RayReg (K := F (m+1)) E u s D c → RayClip E u D c →
    ∀ f : MvPolynomial (Fin (m+1)) (F (m+1)), f ≠ 0 → f.totalDegree ≤ D →
    (∀ i ∈ E, onRay (ray (u i)) f = 0) → E.card ≤ fee*c*D^m

end Erdos1083.PositiveFrameBounds
