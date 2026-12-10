import Submission.BoseChowlaField
import Submission.BoseChowlaCore
import Submission.B3Packing

/-!
# Integer B₃ sets from the Bose--Chowla construction

For every prime power `q > 1` there is a strong B₃ subset of `[1, q³ - 1]`
with exactly `q` elements. The proof keeps all repeated summands: a multiset
of logarithms is lifted to a multiset of field parameters, and equality of
its sum gives equality of monic product polynomials.

This establishes the classical finite construction, not the conjectured
sharp upper bound for arbitrary integer B₃ sets.
-/

namespace BoseChowlaField.CubicData

variable {K L : Type*} [Field K] [Finite K] [Field L] [Algebra K L] {q : ℕ}

/-- The integer set supplied by the cubic field data is strong B₃. -/
theorem integerSet_strongB3 (D : CubicData K L q) : B3Packing.StrongB3 D.integerSet := by
  intro m₁ m₂ hm₁ hm₂ h₁ h₂ heq
  obtain ⟨s, rfl⟩ := D.exists_multiset_map_eq h₁
  obtain ⟨t, rfl⟩ := D.exists_multiset_map_eq h₂
  have hs : s.card = 3 := by simpa using hm₁
  have ht : t.card = 3 := by simpa using hm₂
  have hprod := D.prod_eq_of_sum_shiftedExponent_eq (hs.trans ht.symm) heq
  have hst := BoseChowla.multiset_eq_of_prod_eq_three
    D.integral_theta D.degree_theta hs ht hprod
  exact congrArg (Multiset.map D.shiftedExponent) hst

end BoseChowlaField.CubicData

namespace BoseChowla

/-- The classical Bose--Chowla lower construction at every positive prime power. -/
theorem exists_primePower_B3 (p k : ℕ) [Fact p.Prime] (hk : k ≠ 0) :
    ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 ((p ^ k) ^ 3 - 1) ∧
      A.card = p ^ k ∧ B3Packing.StrongB3 A := by
  let D := BoseChowlaField.primePowerData p k hk
  exact ⟨D.integerSet, D.integerSet_subset, D.card_integerSet, D.integerSet_strongB3⟩

/-- Prime-cardinality specialization of the Bose--Chowla construction. -/
theorem exists_prime_B3 (p : ℕ) [Fact p.Prime] :
    ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 (p ^ 3 - 1) ∧
      A.card = p ∧ B3Packing.StrongB3 A := by
  let D := BoseChowlaField.primeData p
  exact ⟨D.integerSet, D.integerSet_subset, D.card_integerSet, D.integerSet_strongB3⟩

end BoseChowla
