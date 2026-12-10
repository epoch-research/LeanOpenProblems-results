import Submission.GnomonicLineCap
import Submission.SphericalPhysical

/-! # Using a fixed positive gnomonic frame in the spherical coordinate API -/
namespace Erdos1083.GnomonicInputs

open SphericalCoordinates

variable {d : ℕ} {P : Finset (E (d+1))} {R : Frame d}

/-- The ordinary line-cap chart and the physical single-site chart are the same function. -/
theorem site_eq (R : Frame d) : GnomonicLineCap.site R = SphericalCoordinates.site R := rfl

/-- Positivity in the given frame opens both its single-site and its pair chart. -/
theorem good_of_pos (hpos : ∀ x ∈ P, 0 < R x 0) : Good R P := by
  refine ⟨fun x hx ↦ (hpos x hx).ne', ?_⟩
  intro x hx y hy
  change R x 0 + R y 0 ≠ 0
  exact (add_pos (hpos x hx) (hpos y hy)).ne'

/-- A cloud in an open hemisphere has no antipodes, without any unit-norm assumption. -/
theorem noAntipodes_of_pos (hpos : ∀ x ∈ P, 0 < R x 0) : NoAntipodes P := by
  intro x hx hneg
  have h : R x 0 < 0 := by simpa using hpos (-x) hneg
  exact (hpos x hx).asymm h

/-- On the retained unit cloud equality of sites implies equality of physical vertices.
Use the existing physical delta polynomial at `x` to distinguish it from any other `y`. -/
theorem site_injOn_of_pos (hp : UnitCloud P) (hpos : ∀ x ∈ P, 0 < R x 0) :
    Set.InjOn (SphericalCoordinates.site R) (P : Set (E (d+1))) := by
  intro x hx y hy hxy
  by_contra hne
  obtain ⟨f, _, h1, h0⟩ :=
    selects_site_metric hp (noAntipodes_of_pos hpos) R (good_of_pos hpos).site x hx
  rw [hxy, h0 y hy (Ne.symm hne)] at h1
  exact zero_ne_one h1

end Erdos1083.GnomonicInputs
