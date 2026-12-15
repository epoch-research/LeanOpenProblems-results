import Submission.Transfer
import Submission.Reverse

namespace Erdos1057
open Filter
open scoped Topology

/-- Erdős 1057 is equivalent to a prime count with an adjustable upper
endpoint and a common multiple of the shifted primes. -/
theorem carmichael_iff_prime_window :
    Tendsto (fun x : ℝ =>
      Real.log (({z : ℕ | IsCarmichael z ∧ (z : ℝ) ≤ x}.ncard : ℝ)) / Real.log x)
      atTop (𝓝 1) ↔ ∀ M : ℕ, 2 ≤ M → ∀ᶠ n : ℕ in atTop, PrimeWindow M n :=
  ⟨prime_window_of_carmichael, carmichael_of_prime_window⟩

end Erdos1057
