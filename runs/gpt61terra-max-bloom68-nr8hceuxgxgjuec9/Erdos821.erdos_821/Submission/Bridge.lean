import Submission.Spec
import Submission.Elementary
import Submission.Equivalent

/-!
# Bridge to the original formulation of Erdős 821

The auxiliary fiber counts in `Elementary` and `Necessary` are definitionally
identical to the original `Erdos821.g`.  We transfer the elementary range and
the conditional equivalence to statements written with that original `g`.
The equivalence alone does not establish its right-hand side, the shifted-smooth
prime density hypothesis.
-/

namespace Erdos821

/-- The original superlevel set is infinite for every `ε ≥ 1`. -/
theorem original_superlevel_infinite_of_one_le (ε : ℝ) (hε : 1 ≤ ε) :
    {n : ℕ | (g n : ℝ) > (n : ℝ) ^ (1 - ε)}.Infinite := by
  change {n : ℕ | (fiberCount n : ℝ) > (n : ℝ) ^ (1 - ε)}.Infinite
  exact erdos_821_of_one_le ε hε

/-- The explicit original proposition is equivalent to the subsequential
shifted-smooth-prime density condition.  This iff does not assert either side. -/
theorem original_iff_shifted_smooth_density :
    (∀ ε > (0 : ℝ), {n : ℕ | (g n : ℝ) > (n : ℝ) ^ (1 - ε)}.Infinite) ↔
      Erdos821Equivalent.ShiftedSmoothDensity := by
  change Erdos821Necessary.NearLinearFibreConjecture ↔
    Erdos821Equivalent.ShiftedSmoothDensity
  exact Erdos821Equivalent.inverse_totient_iff_shifted_smooth_density

end Erdos821

#print axioms Erdos821.original_superlevel_infinite_of_one_le
#print axioms Erdos821.original_iff_shifted_smooth_density
