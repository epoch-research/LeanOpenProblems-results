import Submission.Interfaces

/-! # The cofinal coloring property and the supply of auxiliary primes -/

namespace VDW

open Filter

def CofinalAvoid : Prop := ∀ C : ℕ, 2 ≤ C → ∀ᶠ n in atTop,
  ∃ col : Fin (N C n) → Bool, ∀ v : Row C n, ∃ i j : Fin (K n),
    col (point C n v i) ≠ col (point C n v j)

def PrimeGoal : Prop := ∀ᶠ n : ℕ in atTop,
  ∀ (Z : Type) [Fintype Z], Fintype.card Z ≤ Wd n → ∃ p : Z → ℕ, Function.Injective p ∧
    ∀ z, (p z).Prime ∧ 2^(n^32) ≤ p z ∧ p z ≤ 2^(2*n^32)

end VDW
