import Submission.RootDef

/-!
# Primes beyond the square-root cutoff

On the medium range we still have a positive power of the interval left in
one progression, so a sieve upper bound applies. For the largest primes the
number of available progressions is used instead of a sum over all primes.
-/

set_option autoImplicit false
noncomputable section
namespace E970
open Real Finset Filter

def edge (X : ℝ) := √X * (log X)^2

def medium (X : ℝ) := (pr (√X/2) (edge X)).filter (rootCut X ≤ ·)

def MediumColumn : Prop := ∀ᶠ X : ℝ in atTop, ∀ a : ℤ, ∀ p ∈ medium X,
  col X a p (rootCut X) ≤ (24*X/log X) * (1/(p:ℝ))

def MediumCost : Prop := ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ X : ℝ in atTop, ∀ a : ℤ,
  ∑ p ∈ medium X, col X a p (rootCut X) ≤ C * X * log (log X) / (log X)^2

def LargeCost : Prop := ∀ᶠ X : ℝ in atTop, ∀ (a : ℤ) (Q : Finset ℕ),
  (Q.card:ℝ) ≤ √X → (∀ p ∈ Q, edge X < p) →
  ∑ p ∈ Q, col X a p (rootCut X) ≤ 2 * X * log (log X) / (log X)^2

/-- A progression not covered by the prescribed primes. -/
def Spare : Prop := ∀ᶠ X : ℝ in atTop, ∀ (a : ℤ) (P : Finset ℕ),
  (∀ p ∈ P, Nat.Prime p) → (P.card:ℝ) ≤ √X →
    ∃ n ∈ seg X, ∀ p ∈ P, ¬ (p:ℤ) ∣ (n:ℤ) - a

end E970
