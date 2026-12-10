import Submission.RetainedMotion
import Submission.RetainedCurveCap
import Submission.PhysicalFamilySlice
import Submission.HighMotionSupply

/-! # The inclusive physical motion bound from local interpolation ranks

The cloud, and in the spherical case its chart, are prescribed before any motion is
counted. Both the family-slicing and the physical curve estimates use the canonical
affine degree. The only rank input left is the local rotation law on interpolation packets.
-/
namespace Erdos1083.HighMotionSupply

open MotionMoment3 PolynomialPackets

theorem euclidean_of_localRanks (k q : ℕ) (hq : 0 < q) {θ : ℝ} (hθ : 0 < θ)
    (LE : ∀ Q : Finset (E 3), EuLocalRank Q (Deltas (fun p : E 3 ↦ p.ofLp)) k q) : euclidean θ := by
  filter_upwards [RetainedMotion.euclidean k q hq hθ (PhysicalRank.sliceBound_fin ℂ 3)]
    with n h Q hQ hr hs hl
  exact h Q hQ hr (RetainedCurveCap.euclidean Q hs hQ hl) (LE Q)

theorem spherical_of_localRanks (k q : ℕ) (hq : 0 < q) {θ : ℝ} (hθ : 0 < θ)
    (LS : ∀ (Q : Finset (E 4)) (R : E 4 ≃ₗᵢ[ℝ] E 4),
      (∀ p∈Q, ‖p‖=1) → (∀ p∈Q, (R p) 0 ≠ 0) → SphLocalRank Q (Deltas (PhysicalRank.gnomonic R)) k q) :
    spherical θ := by
  filter_upwards [RetainedMotion.spherical k q hq hθ (PhysicalRank.sliceBound_fin ℂ 3)]
    with n h R Q hu ha hR hQ hr hs hl
  have hneq (x) (hx : x∈Q) (y) (hy : y∈Q) : x ≠ -y := fun h ↦ ha y hy (h ▸ hx)
  have hi : Set.InjOn (PhysicalRank.gnomonic R) (Q : Set (E 4)) := fun x hx y hy e ↦
    (PhysicalRank.gnomonic_eq_or_neg R (hu x hx) (hu y hy) (hR x hx) (hR y hy) e).resolve_right (hneq x hx y hy)
  exact h R Q hu hneq hR hQ hr (RetainedCurveCap.spherical Q R hu hR hi hs hQ hl) (LS Q R hu hR)

end Erdos1083.HighMotionSupply
