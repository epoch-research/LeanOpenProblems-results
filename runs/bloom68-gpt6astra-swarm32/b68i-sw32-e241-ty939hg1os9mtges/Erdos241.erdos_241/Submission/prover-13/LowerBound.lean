import Submission.BoseChowlaAsymptotics
import Submission.BoundedTauberian

/-!
# Unconditional Bose--Chowla asymptotic lower bounds

The proved real-input prime-proximity theorem discharges the only external hypothesis
of `BoseChowlaAsymptotics`. In particular, the normalized `B₃` maximum has liminf at
least one. The extremal function `Erdos241Bounds.maxBh` is definitionally equal to the
function in the problem specification, as checked in the separate root Spec audit.

This standalone module does not import `Submission.Spec` or use its unresolved theorem.
`SharpUpperBound3` remains an explicit, unproved proposition: equivalence with that
proposition is not a proof of the original conjecture.
-/

open Filter Erdos241Bounds
open scoped Asymptotics Topology

namespace BoseChowlaLowerBound

/-- The exact prime-proximity input to the finite-field lower-bound assembly. -/
theorem primeProximity : BoseChowlaAsymptotics.PrimeProximityStatement := by
  intro ε hε
  exact PrimeProximity.prime_proximity hε

/-- Unconditional eventual lower bounds at every fixed order `r ≥ 2`. -/
theorem eventually_lower_bound {r : ℕ} (hr : 2 ≤ r) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      (1 - ε) * (N : ℝ) ^ ((1 : ℝ) / r) ≤ (maxBh N r : ℝ) :=
  BoseChowlaAsymptotics.eventually_lower_bound primeProximity hr

/-- The `B₃` specialization of the unconditional Bose--Chowla lower bound. -/
theorem eventually_lower_bound_three :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      (1 - ε) * (N : ℝ) ^ ((1 : ℝ) / 3) ≤ (maxBh N 3 : ℝ) :=
  BoseChowlaAsymptotics.eventually_lower_bound_three primeProximity

/-- The normalized lower estimate, valid for every fixed order at least two. -/
theorem eventually_ratio_lower_bound {r : ℕ} (hr : 2 ≤ r) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, 1 - ε ≤ BoseChowlaAsymptotics.ratio N r :=
  BoseChowlaAsymptotics.eventually_ratio_lower_bound primeProximity hr ε hε

/-- The normalized `B₃` maximum has real liminf at least one. -/
theorem liminf_ratio_three_ge_one :
    1 ≤ Filter.liminf (fun N : ℕ ↦ BoseChowlaAsymptotics.ratio N 3) atTop :=
  BoseChowlaAsymptotics.liminf_ratio_three_ge_one primeProximity

/-- The same liminf statement written without the normalization abbreviation. -/
theorem liminf_maxBh_ratio_three_ge_one :
    1 ≤ Filter.liminf
      (fun N : ℕ ↦ (maxBh N 3 : ℝ) / (N : ℝ) ^ ((1 : ℝ) / 3)) atTop := by
  simpa only [BoseChowlaAsymptotics.ratio, Nat.cast_ofNat] using liminf_ratio_three_ge_one

/-- The separately stated sharp upper bound for order three. This is a proposition
only: no proof of it, or of the original asymptotic conjecture, is supplied. -/
def SharpUpperBound3 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
    (maxBh N 3 : ℝ) ≤ (1 + ε) * (N : ℝ) ^ ((1 : ℝ) / 3)

/-- The original asymptotic question is now reduced only to the sharp upper bound.
This unconditional equivalence does not assert that either proposition holds. -/
theorem asymptotic_three_iff_sharp_upper :
    ((fun N : ℕ ↦ (maxBh N 3 : ℝ)) ~[atTop]
      (fun N : ℕ ↦ (N : ℝ) ^ ((1 : ℝ) / 3))) ↔ SharpUpperBound3 :=
  BoseChowlaAsymptotics.asymptotic_three_iff_sharp_upper primeProximity

/-- The asymptotic conclusion requires the explicit sharp-upper assumption. -/
theorem asymptotic_three_of_sharp_upper (hUpper : SharpUpperBound3) :
    (fun N : ℕ ↦ (maxBh N 3 : ℝ)) ~[atTop]
      (fun N : ℕ ↦ (N : ℝ) ^ ((1 : ℝ) / 3)) :=
  asymptotic_three_iff_sharp_upper.mpr hUpper

end BoseChowlaLowerBound
