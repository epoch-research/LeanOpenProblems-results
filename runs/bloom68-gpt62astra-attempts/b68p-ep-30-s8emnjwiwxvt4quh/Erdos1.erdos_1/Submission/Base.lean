import FormalConjecturesUtil

/-! Auxiliary definitions for the iterated block construction. -/

namespace SplitDSS

/-- A coefficient in the difference of two subset sums. -/
def Tri (z : ℤ) : Prop := z = -1 ∨ z = 0 ∨ z = 1

/-- An indexed family has no nontrivial signed relation with ternary coefficients. -/
def Independent {ι : Type*} [Fintype ι] (a : ι → ℕ) : Prop :=
  ∀ c : ι → ℤ, (∀ i, Tri (c i)) → (∑ i, c i * (a i : ℤ)) = 0 → ∀ i, c i = 0

/-- A block with only the two nonzero quotients `±1` at multiples of `q`. -/
structure Block (r q : ℕ) where
  b : Fin r → ℕ
  pos : ∀ i, 0 < b i
  bound : ∀ i, 6 * b i ≤ 5 * q
  reduce : ∀ c : Fin r → ℤ, (∀ i, Tri (c i)) →
    (q : ℤ) ∣ (∑ i, c i * (b i : ℤ)) →
    ∃ k : ℤ, Tri k ∧ (∑ i, c i * (b i : ℤ)) = (q : ℤ) * k ∧
      (k = 0 → ∀ i, c i = 0)

/-- The number of digits in the block using the `t`-th Fermat number. -/
def bits (t : ℕ) : ℕ := 2 ^ t + 1

open Classical in
/-- The product of all moduli except the designated one. -/
noncomputable def rest {ι : Type*} [Fintype ι] (q : ι → ℕ) (i : ι) : ℕ :=
  ∏ j ∈ Finset.univ.filter (fun j => j ≠ i), q j

end SplitDSS
