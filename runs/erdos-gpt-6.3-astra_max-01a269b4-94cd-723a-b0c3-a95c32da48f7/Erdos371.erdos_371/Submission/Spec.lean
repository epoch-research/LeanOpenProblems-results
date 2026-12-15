import FormalConjecturesUtil
import Submission.Counting

/-!
# Erdős Problem 371

*Reference:* [erdosproblems.com/371](https://www.erdosproblems.com/371)
-/

namespace Erdos371

/--
Let $P(n)$ denote the largest prime factor of $n$. Show that the set of $n$
with $P(n+1) > P(n)$ has density $\frac{1}{2}$.
-/
theorem erdos_371 :
    { n | Nat.maxPrimeFac (n + 1) > Nat.maxPrimeFac n }.HasDensity (1/2) := by
  unfold Set.HasDensity
  apply ET.Pairs.rise_limit.congr_dist
  exact squeeze_zero (fun _ ↦ dist_nonneg) ET.Pairs.endpoint
    (tendsto_natCast_atTop_atTop.const_div_atTop 2)

-- TODO: add the statements from the additional material
end Erdos371

theorem Erdos371.erdos_371.disproof : ¬ (type_of% @Erdos371.erdos_371) := sorry
