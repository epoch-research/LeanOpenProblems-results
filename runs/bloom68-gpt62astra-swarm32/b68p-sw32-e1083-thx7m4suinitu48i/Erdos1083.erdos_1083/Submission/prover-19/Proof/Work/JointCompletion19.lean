import Submission.Proof.Work.JointMaster19
import Submission.Proof.Work12.PadReduction

/-! # Reverse pricing in the joint polar induction

At each requested loss, the padded residual uses the split estimate at threshold four.
The returned donor blocks use only strictly higher red orders at the original budgets
and blue order. This leaves the four geometric dispatches below.
-/

namespace Erdos1083.PolarJoint19
open PolarClaims5 Filter
open scoped EuclideanGeometry

/-- Realize the reverse call for either compressed mode by the padded split estimate. -/
theorem reverse_step (m : Mode) : ReverseStep m :=
  fun P B e f hPB he hf _ _ _ split higher ε hε ↦
    Pad12.term_of_split_and_higher hPB he hf hε.le (split 4 (by decide) ε hε)
      (fun t het htP ↦ higher t het htP ε hε)

/-- The original distance estimate conditional on just the four geometric dispatches. -/
theorem conjecture_of_four_branches (witt : BareStep .witt) (neg : BareStep .neg)
    (splitBare : BareSplit) (splitPositive : PositiveSplit) :
    ∀ d : ℕ, 3 ≤ d → ∃ o : ℕ → ℝ, o =o[atTop] (1 : ℕ → ℝ) ∧
      ∀ᶠ n : ℕ in atTop, (minimalDistinctDistances (ℝ^d) n : ℝ) =
        (n : ℝ) ^ ((2 : ℝ) / (d : ℝ) - o n) :=
  conjecture_of_reverse (fun | .witt => witt | .neg => neg) splitBare splitPositive reverse_step

end Erdos1083.PolarJoint19
