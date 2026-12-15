import Submission.SynchronizedGaps.Divisible
import Submission.SynchronizedGaps.SpecBridge

/-!
# Synchronized prime-gap limits on an initial interval

This module exposes the exact synchronized initial-interval theorem in the
normalization of `Submission.Spec`. The positive endpoint depends on the fixed
finite family of positive powers. It does not settle Erdős 5 for all `C ≥ 0`.
For an empty family, the component-wise prime-gap assertions are vacuous.

The same imports also provide
`SynchronizedGaps.synchronized_divisible_raw_gaps_syndetic`, a fixed-raw-gap
recurrence theorem with a divisibility constraint.
-/

open Filter
open scoped Topology

namespace Erdos5

/-- For finitely many fixed positive powers, the same positive raw gaps occur
at all scales along common parameters, with the asserted strictly increasing
prime indices and exact normalized-gap limits, for every `C` in some positive
initial interval. -/
theorem synchronized_power_initial_interval {r : ℕ} (q : Fin r → ℕ)
    (hq : ∀ s, 0 < q s) :
    ∃ c : ℝ, 0 < c ∧ c ≤ Maynard.SixthConsecutive.sixthWindow ∧
      ∀ C : ℝ, 0 ≤ C → C ≤ c →
        ∃ (t d : ℕ → ℕ) (m : Fin r → ℕ → ℕ), StrictMono t ∧
          (∀ n, 0 < d n) ∧ (∀ s, StrictMono (m s)) ∧
          (∀ n s, Maynard.PrimeDifferenceLimits.tower (t n) ^ q s <
              Nat.nth Nat.Prime (m s n) ∧
            Nat.nth Nat.Prime (m s n) ≤
              3 * Maynard.PrimeDifferenceLimits.tower (t n) ^ q s ∧
            primeGap (m s n) = d n) ∧
          Tendsto (fun n => (d n : ℝ) /
            Real.log (Maynard.PrimeDifferenceLimits.tower (t n) : ℝ)) atTop (𝓝 C) ∧
          (∀ s, Tendsto (fun n => Erdos5.normalizedGap (m s n))
            atTop (𝓝 (C / (q s : ℝ)))) :=
  SynchronizedGaps.power_joint_initial_interval_strict q hq

#print axioms synchronized_power_initial_interval

end Erdos5
