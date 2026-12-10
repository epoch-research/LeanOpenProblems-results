import Submission.NoWords12
import Submission.WordTerminal13

/-! The branch predicate used by the actual stationary scene. -/
namespace Erdos101.GainWords13

theorem noWords (ht:Mixed29.TightUpper) (ha:Mixed29.NoBalanced)
    (sieve:∀s k t,0<s → 0<k → ∃N,SieveRole28.Uniform.{0,0} s k t N) : NoWords := by
  classical
  intro F L _ _ _ _ p κ ρ _ _ D emb m roots paths
  exact paths.native_forbidden emb ht ha (fun s t hs=>sieve s (max 1 D.M) t hs (by positivity))

end Erdos101.GainWords13

