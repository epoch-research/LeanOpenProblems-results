import Mathlib

namespace SumDistinct

/-- Integer subset-sum evaluation on a finite indexed family. -/
def subsetValue {α : Type*} (w : α → ℤ) (s : Finset α) : ℤ :=
  ∑ i ∈ s, w i

/-- A distinguished gap determines the change in the number of summands. -/
structure Anchored {α : Type*} (w : α → ℤ) (c : ℤ) : Prop where
  injective : Function.Injective (subsetValue w)
  rank : ∀ s t : Finset α, subsetValue w t = subsetValue w s + c →
    t.card = s.card + 1

/-- The finite-set property in the problem, independently of either target theorem. -/
def ValidNatSet (A : Finset ℕ) (N : ℕ) : Prop :=
  A ⊆ Finset.Icc 1 N ∧
    Function.Injective (fun (s : A.powerset) => s.val.sum id)

/-- An anchored integer family with almost optimal absolute span. -/
def SmallAnchored (ε : ℝ) : Prop :=
  ∃ (n D : ℕ) (w : Fin n → ℤ) (c : ℤ),
    2 ≤ D ∧ Anchored w c ∧
    (∑ i, |w i|) + |c| ≤ (D : ℤ) - 1 ∧
    (D : ℝ) ≤ (1 + ε) * (2 : ℝ) ^ n

end SumDistinct
