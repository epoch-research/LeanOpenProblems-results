import Mathlib

/-! Common quantitative extremal-number interfaces for the construction. -/

namespace Turan

open SimpleGraph Filter

/-- A uniform power upper bound, with a positive real constant. -/
def UpperBound {V : Type*} (H : SimpleGraph V) (α : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, (extremalNumber n H : ℝ) ≤ C * (n : ℝ) ^ α

/-- An eventual power lower bound, with a positive real constant. -/
def LowerBound {V : Type*} (H : SimpleGraph V) (α : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    c * (n : ℝ) ^ α ≤ (extremalNumber n H : ℝ)

end Turan
