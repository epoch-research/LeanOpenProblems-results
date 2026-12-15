import Submission.Equivalence
import Submission.SeriesWindow

/-!
# A criterion in terms of the Dirichlet series of `p ↦ gcd(p−1,y!)`
-/

namespace Erdos1057
open Filter
open scoped Topology

/-- To obtain the Carmichael asymptotic it suffices that, at points tending to
2 from the left, the series of `gcd(p−1,y!)` on primes eventually exceeds
`y^16`. Conversely the asymptotic implies faster than polynomial growth. -/
theorem carmichael_iff_series :
    Tendsto (fun x : ℝ =>
      Real.log (({z : ℕ | IsCarmichael z ∧ (z : ℝ) ≤ x}.ncard : ℝ)) / Real.log x)
      atTop (𝓝 1) ↔
      ∀ A : ℕ, 2 ≤ A → ∀ᶠ y : ℕ in atTop, (y : ℝ)^16 < primeSeries A y := by
  rw [carmichael_iff_prime_window]
  exact ⟨fun h A => series_of_windows h A 16, windows_of_series⟩

end Erdos1057
