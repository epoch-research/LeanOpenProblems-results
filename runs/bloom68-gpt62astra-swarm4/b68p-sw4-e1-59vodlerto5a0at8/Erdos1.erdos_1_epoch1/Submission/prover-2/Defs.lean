import FormalConjecturesUtil

/-!
# Signed relations for block constructions

`Free` means that the only relation with coefficients in `{-1,0,1}` is the zero
relation. For an integer weight family this is equivalent to distinct subset sums.
A `Local` block permits a relation modulo `2^h+1`, but the corresponding integer
sum must be exactly `±(2^h+1)` unless the whole relation is zero.
-/

namespace DSS

def Free {ι : Type*} [Fintype ι] (w : ι → ℤ) : Prop :=
  ∀ z : ι → ℤ, (∀ i, -1 ≤ z i ∧ z i ≤ 1) → ∑ i, z i * w i = 0 → ∀ i, z i = 0

def Local (h : ℕ) (c : Fin (h+1) → ℤ) : Prop :=
  (∀ i, 6 * |c i| ≤ 5 * ((2:ℤ)^h+1)) ∧
  ∀ z : Fin (h+1) → ℤ, (∀ i, -1 ≤ z i ∧ z i ≤ 1) →
    (((2:ℤ)^h+1) ∣ ∑ i, z i * c i) →
    (∀ i, z i = 0) ∨ (∑ i, z i*c i) = ((2:ℤ)^h+1) ∨ (∑ i,z i*c i) = -((2:ℤ)^h+1)

end DSS
