import FormalConjecturesUtil

/-! Basic signed-relation and modular-block definitions for the construction. -/

namespace DistinctSum

/-- A possible difference of two bits. -/
def Ternary (z : ℤ) : Prop := z = -1 ∨ z = 0 ∨ z = 1

/-- No nonzero signed relation with coefficients in `{-1,0,1}`. -/
def Free {ι : Type*} [Fintype ι] (a : ι → ℤ) : Prop :=
  ∀ x : ι → ℤ, (∀ i, Ternary (x i)) → (∑ i, x i * a i) = 0 → ∀ i, x i = 0

def modulus (t : ℕ) : ℕ := 2 ^ t + 1

structure Block (t : ℕ) (d : ℤ) where
  b : Fin (t+1) → ℤ
  small : ∀ j, 3 * |b j| ≤ (modulus t : ℤ) * (2 * |d| + 3)
  decode : ∀ x : Fin (t+1) → ℤ, (∀ j, Ternary (x j)) →
    (modulus t : ℤ) ∣ (∑ j, x j * b j) →
    ∃ e : ℤ, Ternary e ∧ (∑ j, x j * b j) = (modulus t : ℤ) * (e * d) ∧
      (e = 0 → ∀ j, x j = 0)

end DistinctSum
