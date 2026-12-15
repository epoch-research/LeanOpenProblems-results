import Submission.DigitProducts
import Submission.FiniteCompactness

/-!
# Dyadic obstruction to a scalar macro digit language

A positive ordered self-representation function cannot be constant on a full
interval `[T,2T]`.  Consequently, even a finite prefix of an independent
local/macro product cannot have a positive constant at all its no-carry block
ends.  The factors may be chosen independently for each prefix.  These are
finite results; they neither prove nor disprove Erdős Problem 66.
-/

namespace Erdos66

open AdditiveCombinatorics

/-- The ordered self-representation function cannot equal the same positive
integer at every point of a dyadic interval. -/
theorem sumRep_not_positive_constant_on_dyadic (A : Set ℕ) (T K : ℕ)
    (hT : 0 < T) (hK : 0 < K) :
    ∃ n : ℕ, T ≤ n ∧ n ≤ 2 * T ∧ sumRep A n ≠ K := by
  classical
  by_contra hnot
  have hconst : ∀ n : ℕ, T ≤ n → n ≤ 2 * T → sumRep A n = K := by
    intro n hn hn'
    by_contra hne
    exact hnot ⟨n, hn, hn', hne⟩
  have hK_even : K % 2 = 0 := by
    have h := sumRep_odd_mod_two A (T - 1)
    have heq : 2 * (T - 1) + 1 = 2 * T - 1 := by omega
    rw [heq, hconst (2 * T - 1) (by omega) (by omega)] at h
    exact h
  have hpos : 0 < sumRep A T := by
    rw [hconst T (by omega) (by omega)]
    exact hK
  rw [sumRep_def] at hpos
  obtain ⟨⟨a, b⟩, hp⟩ := Finset.card_pos.mp hpos
  simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hp
  have hamax : a ≤ max a b := le_max_left _ _
  have hbmax : b ≤ max a b := le_max_right _ _
  have hmaxle : max a b ≤ T := max_le (by omega) (by omega)
  have hmaxmem : max a b ∈ A := by
    by_cases hab : a ≤ b
    · simpa [max_eq_right hab] using hp.2.2
    · have hba : b ≤ a := by omega
      simpa [max_eq_left hba] using hp.2.1
  have hlo : T ≤ 2 * max a b := by omega
  have hhi : 2 * max a b ≤ 2 * T := by omega
  have hpar := sumRep_even_mod_two A (max a b)
  rw [hconst (2 * max a b) hlo hhi, hK_even] at hpar
  simp [hmaxmem] at hpar

/-- A single endpoint factorization, using only equality of the two prefixes
through the target. -/
theorem prefix_product_endpoint_eq
    (A B S : Set ℕ) (M m : ℕ) (hM : 0 < M) (hB : B ⊆ Set.Iio M)
    (hprefix : ∀ n, n ≤ M * m + (M - 1) →
      (n ∈ A ↔ n ∈ blockProduct M B S)) :
    sumRep A (M * m + (M - 1)) = sumRep B (M - 1) * sumRep S m := by
  rw [sumRep_set_local (M * m + (M - 1)) A (blockProduct M B S) hprefix]
  exact sumRep_blockProduct_end M m B S hM hB

/-- If the first endpoint is nonzero, the endpoint counts over a dyadic macro
interval have spread at least the entire local endpoint factor. -/
theorem prefix_product_endpoint_spread
    (A B S : Set ℕ) (M T : ℕ) (hM : 0 < M) (hT : 0 < T)
    (hB : B ⊆ Set.Iio M)
    (hprefix : ∀ n, n < M * (2 * T + 1) →
      (n ∈ A ↔ n ∈ blockProduct M B S))
    (hpositive : 0 < sumRep A (M * T + (M - 1))) :
    ∃ m : ℕ, T ≤ m ∧ m ≤ 2 * T ∧
      (sumRep A (M * m + (M - 1)) + sumRep B (M - 1) ≤
          sumRep A (M * T + (M - 1)) ∨
       sumRep A (M * T + (M - 1)) + sumRep B (M - 1) ≤
          sumRep A (M * m + (M - 1))) := by
  have hfactor (m : ℕ) (hm : m ≤ 2 * T) :
      sumRep A (M * m + (M - 1)) = sumRep B (M - 1) * sumRep S m := by
    apply prefix_product_endpoint_eq A B S M m hM hB
    intro n hn
    apply hprefix n
    have hh := Nat.mul_le_mul_left M hm
    have hbound : M * m + (M - 1) < M * (2 * T + 1) := by
      rw [Nat.mul_add, Nat.mul_one]
      omega
    exact lt_of_le_of_lt hn hbound
  have hST : 0 < sumRep S T := by
    by_contra hn
    have hz : sumRep S T = 0 := Nat.eq_zero_of_not_pos hn
    rw [hfactor T (by omega), hz, Nat.mul_zero] at hpositive
    omega
  obtain ⟨m, hm, hm', hne⟩ :=
    sumRep_not_positive_constant_on_dyadic S T (sumRep S T) hT hST
  refine ⟨m, hm, hm', ?_⟩
  rw [hfactor m hm', hfactor T (by omega)]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · left
    have hh := Nat.mul_le_mul_left (sumRep B (M - 1)) (show sumRep S m + 1 ≤ sumRep S T by omega)
    simpa [Nat.mul_add] using hh
  · right
    have hh := Nat.mul_le_mul_left (sumRep B (M - 1)) (show sumRep S T + 1 ≤ sumRep S m by omega)
    simpa [Nat.mul_add] using hh


/-- On an actual prefix which is a local/macro product, a nonempty endpoint
factor prevents a positive constant on all no-carry block endpoints in a
whole dyadic macro interval.  The prefix and both factors may vary with the
scale. -/
theorem prefix_product_endpoint_not_positive_constant
    (A B S : Set ℕ) (M T K : ℕ) (hM : 0 < M) (hT : 0 < T) (hK : 0 < K)
    (hB : B ⊆ Set.Iio M) (hd : 0 < sumRep B (M - 1))
    (hprefix : ∀ n, n < M * (2 * T + 1) →
      (n ∈ A ↔ n ∈ blockProduct M B S)) :
    ∃ m : ℕ, T ≤ m ∧ m ≤ 2 * T ∧
      sumRep A (M * m + (M - 1)) ≠ sumRep B (M - 1) * K := by
  obtain ⟨m, hm, hm', hne⟩ := sumRep_not_positive_constant_on_dyadic S T K hT hK
  refine ⟨m, hm, hm', ?_⟩
  have hbound : M * m + (M - 1) < M * (2 * T + 1) := by
    have hh := Nat.mul_le_mul_left M hm'
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have hlocal : sumRep A (M * m + (M - 1)) =
      sumRep (blockProduct M B S) (M * m + (M - 1)) := by
    apply sumRep_set_local
    intro n hn
    exact hprefix n (lt_of_le_of_lt hn hbound)
  rw [hlocal, sumRep_blockProduct_end M m B S hM hB]
  intro heq
  exact hne (Nat.eq_of_mul_eq_mul_left hd heq)

end Erdos66
