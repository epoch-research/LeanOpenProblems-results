import FormalConjecturesUtil
import Submission.Density

/-!
# Erdős Problem 41

*Reference:* [erdosproblems.com/41](https://www.erdosproblems.com/41)
-/

open Filter Set

namespace Erdos41
variable {α : Type} [AddCommMonoid α]

/--
`NtupleCondition A n` says that the sum of `n` elements of `A` determines the summands,
counted with multiplicity and up to permutation.

Multisets allow a summand to occur more than once, while multiset equality identifies precisely the
trivial coincidences obtained by reordering the summands.
-/
def NtupleCondition (A : Set α) (n : ℕ) : Prop :=
  ∀ I J : Multiset α,
    (∀ i ∈ I, i ∈ A) →
    (∀ j ∈ J, j ∈ A) →
    I.card = n →
    J.card = n →
    I.sum = J.sum →
    I = J

/-- The finite counting bound makes failure of the conjecture equivalent to an
ordinary eventual positive lower bound, without any extra filter hypotheses. -/
lemma liminf_eq_zero_iff_no_lower_bound (A : Set ℕ) (h_triple : NtupleCondition A 3) :
    (Filter.atTop.liminf (fun N =>
      (A ∩ Icc 1 N).ncard / (N : ℝ) ^ (1 / 3 : ℝ)) = 0) ↔
    ¬ ∃ ε : ℝ, 0 < ε ∧ ∃ M : ℕ, ∀ N ≥ M,
      ε * (N : ℝ) ^ (1 / 3 : ℝ) ≤ (A ∩ Icc 1 N).ncard := by
  have h : Erdos41Aux.UniqueSums A 3 := h_triple
  have hr := not_congr (Erdos41Aux.liminf_ne_zero_iff_count_lower_bound h)
  unfold Erdos41Aux.normalizedCount Erdos41Aux.count at hr
  simpa only [not_not] using hr

/--
Let $A \subset \mathbb{N}$ be an infinite set such that the triple sums $a+b+c$ are all distinct
for $a,b,c \in A$ (aside from the trivial coincidences). Is it true that
$$\liminf_{N \to \infty} \frac{\lvert A \cap \{1,\ldots,N\}\rvert}{N^{1/3}}=0?$$
-/
theorem erdos_41 (A : Set ℕ) (h_triple : NtupleCondition A 3) (h_infinite : A.Infinite) :
    Filter.atTop.liminf (fun N => (A ∩ Icc 1 N).ncard / (N : ℝ)^(1/3 : ℝ)) = 0 := by
  sorry

end Erdos41

theorem Erdos41.erdos_41.disproof : ¬ (type_of% @Erdos41.erdos_41) := sorry
