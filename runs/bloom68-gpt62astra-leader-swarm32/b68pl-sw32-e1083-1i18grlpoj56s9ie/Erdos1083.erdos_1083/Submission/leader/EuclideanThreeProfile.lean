import Submission.EuclideanThreeNativeRows
import Submission.EuclideanThreeControlLaw
import Submission.HighMotionSupply

/-! # The Euclidean three-dimensional induction step

The line clipping and pin selection are performed on a single retained cloud.
Its true Euclidean direction marginals and its rich affine-motion second
moment, at the same original population scale, yield the profile used by the
all-dimensional Householder energy theorem.
-/

namespace Erdos1083.EuclideanThreeProfile
open EuclideanThreeRows HouseholderScale HouseholderRows Filter Finset

variable {K : Type} [Field K] {fee : ℕ}

/-- Eventual rank profile.  `scope` and `ci` are the actual radial estimates;
`hmotion` concerns every finite set of genuine Euclidean isometries. -/
theorem profile (scope : ∀ η : ℝ, 0 < η → Scope η) (ci : UnitRowInterpolation)
    (law : EuclideanThreeMeasurements.ControlLaw K fee)
    (hmotion : ∀ θ : ℝ, 0 < θ → HighMotionSupply.euclidean θ) :
    RankProfile (Point ≃ᵃⁱ[ℝ] Point) K 2 (fun _ : Finset Point ↦ True) := by
  intro δ hδ ξ hξ
  refine ⟨_, allowance_nonneg 2 fee 100000000, ?_⟩
  filter_upwards [eventually_native hδ (scope ξ hξ) ci, hmotion ξ hξ,
      eventually_ge_atTop 1] with n hr hm hn P hP _ hs
  have hα : alpha 2 = (2:ℝ)/3 := by norm_num [alpha]
  rw [hα] at hs
  obtain ⟨Q,G,S,h,_,_,r,_⟩ := hr P hP hs
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hD := (degree_bounds (m:=2) hn hξ.le).2.1
  have hpal : distinctDistances Q ≤ degree 2 n ξ := by
    apply Nat.cast_le (α:=ℝ) |>.mp
    apply h.original_palette.trans ((Real.rpow_le_rpow_of_exponent_le hn' ?_).trans hD)
    rw [hα]; linarith
  have hJ : degreeLimit n ξ ≤ degree 2 n ξ := by
    rw [degree, hα]; exact Nat.floor_le_ceil _
  have data : EuclideanThreeMeasurements.Data S (degreeLimit n ξ) :=
    ⟨r.fiber_on, fun p Z h₁ h₂ => r.pair_marginals p (fun z : Z ↦ z.val)
        (fun z ↦ ⟨h₁ _ z.property,h₂ _ z.property⟩)⟩
  have mt := hm Q h.upper (h.half.trans (Nat.mul_le_mul_right _ (by decide : 2 ≤ 4)))
      ((Nat.pow_le_pow_left (Nat.le_succ _) 3).trans h.cube) h.line_cap
  exact ⟨Q,h.subset,law hn hξ.le h.upper h.half hpal hJ r.subset r.dense data mt⟩

/-- Endpoint on the concrete Euclidean dimension-cap predicate. -/
theorem cap [Infinite K] (scope : ∀ η : ℝ, 0 < η → Scope η) (ci : UnitRowInterpolation)
    (law : EuclideanThreeMeasurements.ControlLaw K fee)
    (hmotion : ∀ θ : ℝ, 0 < θ → HighMotionSupply.euclidean θ) : DimensionCap.Euclidean 3 :=
  euclidean_of_profile (profile scope ci law hmotion)

end Erdos1083.EuclideanThreeProfile
