import Submission.GPY.VaughanMean
import Submission.GPY.BVViaVaughan

/-!
# Power-level Bombieri–Vinogradov from the remaining small-conductor input

The primitive-character Vaughan mean is proved unconditionally in
`GPY.VaughanMean`.  Consequently the power-level maximal
Bombieri–Vinogradov proposition follows from the explicitly stated
small-conductor Siegel–Walfisz proposition alone.  Combining this with the
two explicit GPY local-divisor inputs yields the actual cofinal zero-gap
statement and a subsequence converging to zero.

The Siegel–Walfisz proposition is proved later in
`GPY.UnconditionalDistribution`.  The alternative high-smoothing route used
by `GPY.SmallGaps` does not assume the two original local-divisor propositions;
none is declared as an axiom.
-/

open Filter
open scoped Topology

namespace GPY.BVFromSW

open GPY.VaughanMean GPY.BVViaVaughan GPY.SmallConductors GPY.BVStandard
open GPY.LocalUniformInput

/-- The verified Vaughan mean reduces the precise power-level BV proposition
to small-conductor Siegel–Walfisz. -/
theorem powerBV_of_SW (hSW : SmallConductorSiegelWalfisz) : PowerLevelEndpointBV :=
  powerBV_of_vaughan_and_SW vaughanPrimitiveMaximalMean hSW

/-- Conditional only on the explicitly isolated small-conductor and two
local-divisor estimates, normalized consecutive prime gaps are cofinally
smaller than every positive `ε`. -/
theorem small_gap_of_SW_and_uniform_local
    (hSW : SmallConductorSiegelWalfisz)
    (hmass : UniformLocalMassEvaluation) (hprime : UniformLocalPrimeEvaluations) :
    ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ n ≥ N, Erdos5.normalizedGap n < ε :=
  small_gap_of_vaughan_SW_and_uniform_local vaughanPrimitiveMaximalMean hSW hmass hprime

/-- Under the same three inputs, the normalized gaps have a strictly
increasing subsequence converging to the specified value zero. -/
theorem zero_subsequence_of_SW_and_uniform_local
    (hSW : SmallConductorSiegelWalfisz)
    (hmass : UniformLocalMassEvaluation) (hprime : UniformLocalPrimeEvaluations) :
    ∃ n : ℕ → ℕ, StrictMono n ∧
      Tendsto (fun i => Erdos5.normalizedGap (n i)) atTop (𝓝 0) :=
  zero_subsequence_of_vaughan_SW_and_uniform_local vaughanPrimitiveMaximalMean hSW hmass hprime

#print axioms powerBV_of_SW
#print axioms small_gap_of_SW_and_uniform_local
#print axioms zero_subsequence_of_SW_and_uniform_local

end GPY.BVFromSW
