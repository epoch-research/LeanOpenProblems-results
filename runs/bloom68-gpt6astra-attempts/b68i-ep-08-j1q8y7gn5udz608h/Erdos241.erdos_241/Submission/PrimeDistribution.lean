import Submission.PrimeDistribution.Primes
import Submission.PrimeDistribution.LowerBound

/-!
# The analytic lower-bound input for strong B₃ sets

Main theorem:
`Erdos241.PrimeDistribution.eventually_exists_prime_near`.
For every positive `ε`, all sufficiently large real `x` have a prime in
`[(1-ε)*x, x]`.

Application:
`Erdos241.PrimeDistribution.eventually_one_sub_le_ratio` gives the full eventual
Bose–Chowla lower coefficient. The extended-real formulation is
`Erdos241.PrimeDistribution.one_le_liminf_ratio`.
No matching upper bound or asymptotic equivalence for the extremal function is
asserted here.

The proof is unconditional and includes Newman's Tauberian theorem. It uses only
proved mathlib results and the existing Bose–Chowla/extremal modules.
-/
