import Submission.Proof.Work.JointCompletion19
import Submission.Proof.Work.BareSplit27

/-! # The bare split branch of the joint induction

In dimension two, every strict promotion already has an effective budget of one.
Thus the bare split branch also yields the planar exponent without any of the
three remaining geometric hypotheses.
-/

namespace Erdos1083.PolarJoint19
open PolarClaims5 Filter
open scoped EuclideanGeometry

/-- The bare split consumes the strict-leaf bill but needs no estimate from the gate. -/
theorem plain_split : BareSplit :=
  fun d hd _gate L _hL _ε hε bill ↦ BareSplit27.branch d L hd hε bill

/-- The original conjecture conditional on the remaining three geometric branches. -/
theorem conjecture_of_three_branches (witt : BareStep .witt) (neg : BareStep .neg)
    (positive : PositiveSplit) :
    ∀ d : ℕ, 3 ≤ d → ∃ o : ℕ → ℝ, o =o[atTop] (1 : ℕ → ℝ) ∧
      ∀ᶠ n : ℕ in atTop, (minimalDistinctDistances (ℝ^d) n : ℝ) =
        (n : ℝ) ^ ((2 : ℝ) / (d : ℝ) - o n) :=
  conjecture_of_four_branches witt neg plain_split positive

/-- Unconditional planar exponent for the original distinct-distance function. -/
theorem planar : ∃ o : ℕ → ℝ, o =o[atTop] (1 : ℕ → ℝ) ∧ ∀ᶠ n : ℕ in atTop,
    (minimalDistinctDistances (ℝ^2) n : ℝ) = (n : ℝ) ^ (1 - o n) := by
  suffices H : ∀ ε : ℝ, 0 < ε → SplitClaim RealCanon 2 0 0 4 ε by
    simpa using RootConclusion.exponent_of_split (by decide : 2 ≤ 2) (by decide : 1 ≤ 4) H
  intro ε hε
  apply BareSplit27.branch 2 4 (by decide) hε
  apply PolarPeel32.split_dirty (by decide) (by decide) hε.le (by decide)
  intro t v ht hv hlt
  by_cases h : 2 - t = 1
  · exact splitClaim_a_one h hv (by decide) hε.le
  · exact splitClaim_b_one (by omega) ht (by decide) hε.le

end Erdos1083.PolarJoint19
