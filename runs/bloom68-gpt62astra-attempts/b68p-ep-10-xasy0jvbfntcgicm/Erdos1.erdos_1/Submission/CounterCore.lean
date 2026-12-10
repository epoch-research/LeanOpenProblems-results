import Mathlib

namespace Erdos1.Counter

/-- Ternary relations of the indexed integer weights are trivial. -/
def Independent {ι : Type*} [Fintype ι] (w : ι → ℤ) : Prop :=
  ∀ e : ι → ℤ, (∀ i, |e i| ≤ 1) → (∑ i, e i * w i) = 0 → ∀ i, e i = 0

/-- All signed differences in the zero residue class lift to at most a single carry.
There is no nontrivial difference with zero carry. -/
def Carry {ι : Type*} [Fintype ι] (q : ℤ) (b : ι → ℤ) : Prop :=
  ∀ e : ι → ℤ, (∀ i, |e i| ≤ 1) → q ∣ (∑ i, e i * b i) →
    ∃ z : ℤ, |z| ≤ 1 ∧ (∑ i, e i * b i) = q * z ∧ (z = 0 → ∀ i, e i = 0)

end Erdos1.Counter
