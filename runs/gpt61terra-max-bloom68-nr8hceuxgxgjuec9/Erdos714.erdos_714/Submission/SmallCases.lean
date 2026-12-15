import Submission.Affine
import Submission.Triple

/-!
The unconditional `r = 2` and `r = 3` cases of Erdős 714.  The general
case is not assumed or used.
-/

open Filter SimpleGraph

namespace Erdos714SmallCases

/-- The conjectured eventual lower bound holds for each `r` with `2 ≤ r ≤ 3`. -/
theorem erdos_714_for_two_or_three (r : ℕ) (hr : 2 ≤ r) (hr' : r ≤ 3) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      c * (n : ℝ) ^ ((2 : ℝ) - 1 / (r : ℝ)) ≤
        (extremalNumber n (completeBipartiteGraph (Fin r) (Fin r)) : ℝ) := by
  have h : r = 2 ∨ r = 3 := by omega
  rcases h with rfl | rfl
  · exact Erdos714AffineIndependent.erdos_714_r2
  · exact Erdos714Triple.erdos_714_r3

end Erdos714SmallCases
