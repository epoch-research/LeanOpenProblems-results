import Submission.PhaseSeedCoordinates

/-! The exact Cartesian unit bars. Folding turns the physical difference
`p_i - p_e` into the sum of the two displayed coordinate vectors. -/

noncomputable section
namespace Erdos97.Counter.SeedData

/-- The squared length is the same at either endpoint: the chord and the
common midpoint offset are perpendicular. -/
lemma cartesian_bar {v w t : ℝ} (hb : BendBounds (bendA v w) (bendB v w))
    (ht : t = v ∨ t = w) :
    (richX t + weakX v w) ^ 2 + (richY t + weakY v w) ^ 2 = 1 := by
  calc
    _ = (offset (bendA v w) (bendB v w) ^ 2 + bendB v w) * (1 + bendA v w) := by
      rcases ht with rfl | rfl <;> unfold richX richY weakX weakY sag bendA bendB <;> ring
    _ = 1 := by
      rw [hb.length_sq, sub_add_cancel]
      have ha : 0 ≤ bendA v w := by unfold bendA; positivity
      exact div_mul_cancel₀ _ (by linarith only [ha] : 1 + bendA v w ≠ 0)

end Erdos97.Counter.SeedData
