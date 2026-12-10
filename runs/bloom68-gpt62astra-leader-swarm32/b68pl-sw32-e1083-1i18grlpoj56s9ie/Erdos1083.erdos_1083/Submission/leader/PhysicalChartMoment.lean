import Submission.PhysicalChartPackets
import Submission.AsymptoticMotionMoment

/-! # High partial isometries with chart-wise interpolation and curve caps -/
namespace Erdos1083.PhysicalRank
open Finset Filter PolynomialPackets ColoredLocalization MotionMoment3
noncomputable section
attribute [local instance] Classical.propDecidable

variable {γ : Type*}
private lemma adapt {n : ℕ} (hn : 0 < n) (s : ℝ) (z M A : ℝ) (hz : z ≤ M*(n:ℝ)^(2*(s/4)))
    (hM : M ≤ A) : z ≤ A*(n:ℝ)^(s/2) := by
  calc z ≤ M*(n:ℝ)^(2*(s/4)) := hz
       _ = M*(n:ℝ)^(s/2) := by ring_nf
       _ ≤ _ := by gcongr

/-- Euclidean high partial isometries under an actual curve-mass and common slice bound.
The local-estimate tolerance `slack θ / 4` accounts for the `n^(2ε)` in the Study bound. -/
theorem eventual_euclidean_curve_tail (L : Type*) [Field L] [Algebra ℝ L] [Infinite L]
    (C : ℕ) (M θ : ℝ) (hθ : 0 < θ) (hslice : ∀D, 0 < D → SliceBound L (Fin 3) D C) :
    ∀ᶠ n : ℕ in atTop, ∀(P:Finset (E 3)) (G:Finset γ) (f:γ→E 3→E 3) (B a z:ℝ),
      P.card ≤ n → (n:ℝ) ≤ M*P.card → (∀g∈G, Isometry (f g)) → B ≤ M*(n:ℝ)^((1:ℝ)/2) →
      0 ≤ a → a ≤ M → 0 ≤ z → z ≤ M*(n:ℝ)^(2*(slack θ/4)) →
      RealCurveCap L (fun p : E 3 => p.ofLp) P B → LocalEstimate P (Deltas (fun p : E 3 => p.ofLp)) G f a z →
      (∑g∈G with (n:ℝ)^((2:ℝ)/3+θ) ≤ (mass (f g) P P:ℝ), (mass (f g) P P:ℝ)^2) ≤ (n:ℝ)^((10:ℝ)/3+θ) := by
  let A := max M (rankConstant 3 C : ℝ)
  have hA : M ≤ A := le_max_left _ _
  filter_upwards [eventual_high_tail_const (γ:=γ) (E 3) θ hθ A,eventually_gt_atTop (0:ℕ)] with n h hn
  intro P G f B a z hPn hRet hf hB ha haM hz hzM hcurve hloc
  apply h P G f _ B a z _ hPn (hRet.trans (by gcongr)) hf (hB.trans (by gcongr)) ha (haM.trans hA) hz
    (adapt hn _ _ _ _ hzM hA) (le_max_right _ _) (euclidean_packets L P B C hcurve hslice) hloc

/-- Spherical version: counting takes place on the actual Euclidean `4`-vectors of norm
one, not distances in the possibly very distorted gnomonic chart. -/
theorem eventual_gnomonic_curve_tail (L : Type*) [Field L] [Algebra ℝ L] [Infinite L]
    (C : ℕ) (M θ : ℝ) (hθ : 0 < θ) (hslice : ∀D, 0 < D → SliceBound L (Fin 3) D C) :
    ∀ᶠ n : ℕ in atTop, ∀(R:E 4 ≃ₗᵢ[ℝ] E 4) (P:Finset (E 4)) (G:Finset γ) (f:γ→E 4→E 4) (B a z:ℝ),
      (∀p∈P, ‖p‖=1) → (∀p∈P, (R p) 0≠0) → P.card ≤ n → (n:ℝ) ≤ M*P.card →
      (∀g∈G, Isometry (f g)) → B ≤ M*(n:ℝ)^((1:ℝ)/2) → 0 ≤ a → a ≤ M → 0 ≤ z → z ≤ M*(n:ℝ)^(2*(slack θ/4)) →
      RealCurveCap L (gnomonic R) P B → LocalEstimate P (Deltas (gnomonic R)) G f a z →
      (∑g∈G with (n:ℝ)^((2:ℝ)/3+θ) ≤ (mass (f g) P P:ℝ), (mass (f g) P P:ℝ)^2) ≤ (n:ℝ)^((10:ℝ)/3+θ) := by
  let A := max M (rankConstant 3 C : ℝ)
  have hA : M ≤ A := le_max_left _ _
  filter_upwards [eventual_high_tail_const (γ:=γ) (E 4) θ hθ A,eventually_gt_atTop (0:ℕ)] with n h hn
  intro R P G f B a z hu hR hPn hRet hf hB ha haM hz hzM hcurve hloc
  apply h P G f _ B a z _ hPn (hRet.trans (by gcongr)) hf (hB.trans (by gcongr)) ha (haM.trans hA) hz
    (adapt hn _ _ _ _ hzM hA) (le_max_right _ _) (gnomonic_packets L R P B C hu hR hcurve hslice) hloc

end
end Erdos1083.PhysicalRank
