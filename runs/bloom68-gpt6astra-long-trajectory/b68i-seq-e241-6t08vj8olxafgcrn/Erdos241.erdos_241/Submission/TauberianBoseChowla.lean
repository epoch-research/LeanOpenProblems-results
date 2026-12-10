import Submission.TauberianPrimeNumber
import Submission.PrimePowerDensity

/-!
# The unconditional sharp Bose--Chowla asymptotic lower bound

`Submission.TauberianPrimeNumber` proves the previously missing analytic input,
`psi x / x → 1`, without importing `Submission.Spec`.
This integration file imports the verified extremal function and density
reduction to discharge the old density premise. It does not import either
conjectural declaration; `Submission.Spec` imports this completed lower bound.

Only the verified finite construction, monotonicity/interpolation, and the new
analytic proof are used. Neither `Erdos241.erdos_241` nor its proposed disproof is
used. The matching sharp upper bound and the full B₃ asymptotic remain unresolved.
-/

open Filter
open scoped Topology

namespace BoseChowla

/-- Every fixed relative interval below a sufficiently large real endpoint contains
a prime power. The former analytic hypothesis is now a proved theorem. -/
theorem primePowerRelativeDensity : PrimePowerRelativeDensity :=
  primePowerRelativeDensity_of_psi_ratio_tendsto zero_lt_one Tauberian.psi_ratio_tendsto

/-- The real-endpoint relative-gap statement, with all hypotheses displayed. -/
theorem eventually_exists_primePower_in_relative_interval {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε < 1) :
    ∀ᶠ x : ℝ in atTop, ∃ q : ℕ,
      IsPrimePow q ∧ (1 - ε) * x < (q : ℝ) ∧ (q : ℝ) ≤ x :=
  primePowerRelativeDensity ε hε hε1

end BoseChowla

namespace Erdos241

/-- The sharp Bose--Chowla **lower** constant, now unconditional. This is not a
proof of the matching upper bound or the full B₃ asymptotic. -/
theorem eventually_f_three_lower {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      (1 - ε) * (N : ℝ) ^ ((1 : ℝ) / 3) ≤ (f N 3 : ℝ) :=
  eventually_f_three_lower_of_primePowerRelativeDensity
    BoseChowla.primePowerRelativeDensity hε

/-- Explicit-threshold form of the unconditional sharp lower bound. -/
theorem f_three_lower {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      (1 - ε) * (N : ℝ) ^ ((1 : ℝ) / 3) ≤ (f N 3 : ℝ) :=
  Filter.eventually_atTop.mp (eventually_f_three_lower hε)

end Erdos241
