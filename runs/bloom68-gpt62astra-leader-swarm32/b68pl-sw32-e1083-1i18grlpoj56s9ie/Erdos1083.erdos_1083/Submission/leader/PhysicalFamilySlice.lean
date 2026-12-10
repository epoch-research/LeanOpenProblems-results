import Submission.FamilyRank
import Submission.PhysicalRank

/-!
# Bounded-shift interpolation for the physical rank estimate

The isolated-family Hilbert bound supplies the slicing hypothesis on any finite set of
variables. In three physical dimensions its dilation factor is four, independent of the
field, system and degree. Characteristic zero allows counting distinct generic sheets.
-/

namespace Erdos1083.PhysicalRank

open MvPolynomial

/-- The slicing input to `rank_le`, with the ambient-dimension-plus-one dilation. -/
theorem sliceBound_fin (L : Type*) [Field L] [CharZero L] (d D : ℕ) :
    SliceBound L (Fin d) D (d+1) := by
  classical
  rintro _ F rfl hD U j hU
  have hh := FamilyInterpolation.hilb_family_lower_fin (d := d) (k := j)
    (fun f : F ↦ f.val) (fun f ↦ hD _ f.property) U (by simpa using hU) D
  simpa only [Nat.add_mul, one_mul] using hh

end Erdos1083.PhysicalRank
