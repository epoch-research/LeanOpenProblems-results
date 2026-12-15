import Mathlib

namespace Erdos1057

/-- Prime count at a variable scale, with all the predecessors dividing a
common modulus. `M` controls the relative loss in the exponent. -/
def PrimeWindow (M n : ℕ) : Prop :=
  ∃ L w : ℕ, 0 < L ∧ L ≤ (n^n)^2 ∧ 1 ≤ w ∧ w ≤ 3*n ∧
    ∃ P : Finset ℕ, n^((M-1)*w) ≤ P.card ∧
      ∀ p ∈ P, p.Prime ∧ p ≤ n^(M*w) ∧ p-1 ∣ L

end Erdos1057
