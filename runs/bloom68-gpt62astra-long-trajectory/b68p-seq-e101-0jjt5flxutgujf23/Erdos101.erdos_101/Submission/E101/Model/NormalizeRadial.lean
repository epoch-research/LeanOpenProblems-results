import Submission.E101.Model.NormalizeLine

/-! # The finite nonzero stratum of the radial skew product -/
namespace E101.Model.Normalize
open Process E101.Bundle Stationary MeasureTheory Radial Set
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] [AddAction Cell Ω] {μ : Measure Ω} {r : ℕ}
  {F : ProfileFrame Ω r} {c : Ω → Vec r} (L : LineScale μ F c)

@[simp] theorem unscale_end (e : Direction ℝ) : unscale (boundary e) = 0 := by simp [unscale]

theorem measurable_scalar : Measurable (unscale (V := ℝ)) := continuous_height.measurable.inv.smul measurable_subtype_coe

/-- The total readback sends the boundary to zero; these are not finite
vectors. Consequently `unscale ≠ 0` selects *exactly* the required stratum. -/
theorem finite_nonzero_iff (x : Fiber ℝ) : unscale x ≠ 0 ↔ ∃ t : ℝ, t ≠ 0 ∧ finite t = x := by
  refine ⟨fun h => ?_,fun ⟨t,ht,e⟩ => e ▸ (by simpa only [unscale_finite] using ht)⟩
  rcases finite_or_boundary x with ⟨t,rfl⟩ | ⟨e,rfl⟩
  · exact ⟨t,by simpa only [unscale_finite] using h,rfl⟩
  · simp at h

@[simp] theorem LineScale.unscale_transport (g : Cell) (z : Ω) (x : Fiber ℝ) :
    unscale (L.radial.transport g z x) = L.mult g z * unscale x := by
  rcases finite_or_boundary x with ⟨t,rfl⟩ | ⟨e,rfl⟩
  · simp
  · change unscale (transport (L.equiv g z) (boundary e)) = _; simp

structure FiniteLaw (L : LineScale μ F c) (ν : Measure (Ω × Fiber ℝ)) : Prop where
  base : MeasurePreserving Prod.fst ν μ
  erg : PairErgodic (L.radial.shift (1,0)) (L.radial.shift (0,1)) ν
  nonzero : ∀ᵐ u ∂ν, unscale u.2 ≠ 0

end
end E101.Model.Normalize
