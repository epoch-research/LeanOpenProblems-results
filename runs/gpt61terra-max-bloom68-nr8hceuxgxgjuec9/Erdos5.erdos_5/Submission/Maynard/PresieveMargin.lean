import Submission.Maynard.PresieveDetector

/-!
# Factoring the finite pre-sieve margin

For positive divisor coordinates coprime to `W` and a reduced pre-sieve
class, the exact local margin is expressed in the original quadratic forms
with factors `1/φ(W)` and `1/W`.  No positivity or asymptotic evaluation
of those forms is assumed or concluded.
-/

open Finset
open scoped BigOperators

namespace Maynard.PresieveMargin

open Maynard.MultiProgressions Maynard.Presieve Maynard.PresieveLocal
open Maynard.PresieveDetector

/-- Exact factorization of the pre-sieved local margin. -/
theorem preLocalMargin_eq {k : ℕ} {W : ℕ} (hW : 0 < W) (X v : ℕ)
    (D : Finset (Fin k → ℕ)) (coeff : (Fin k → ℕ) → ℝ) (h : Fin k → ℕ)
    (hpos : ∀ d ∈ D, ∀ j, 0 < d j)
    (hcop : ∀ d ∈ D, Nat.Coprime W (∏ j, d j))
    (hred : ∀ i, Nat.Coprime (v + h i) W) :
    preLocalMargin X W v D coeff h =
      (1 / (W.totient : ℝ)) * (∑ i, primeMain X D coeff h i) -
        Real.log (3 * (X : ℝ)) * ((1 / (W : ℝ)) * massMain X D coeff h) := by
  unfold preLocalMargin
  rw [preMassMain_eq hW X v D coeff h hpos hcop]
  simp_rw [prePrimeMain_eq hW X v D coeff h _ hpos hcop (hred _)]
  rw [Finset.mul_sum]

#print axioms preLocalMargin_eq

end Maynard.PresieveMargin
