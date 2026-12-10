import FormalConjecturesUtil
import Submission.Codes
import Submission.Companion
import Submission.Realization

/-!
# Erdős Problem 1

*Reference:* [erdosproblems.com/1](https://www.erdosproblems.com/1)
-/

open Filter

open scoped Topology Real

namespace Erdos1

/--
A finite set of naturals $A$ is said to be a sum-distinct set for $N \in \mathbb{N}$ if
$A\subseteq\{1, ..., N\}$ and the sums $\sum_{a\in S}a$ are distinct for all $S\subseteq A$
-/
abbrev IsSumDistinctSet (A : Finset ℕ) (N : ℕ) : Prop :=
    A ⊆ Finset.Icc 1 N ∧ (fun (⟨S, _⟩ : A.powerset) => S.sum id).Injective

/--
If $A\subseteq\{1, ..., N\}$ with $|A| = n$ is such that the subset sums $\sum_{a\in S}a$ are
distinct for all $S\subseteq A$ then
$$
  N \gg 2 ^ n.
$$
-/
theorem erdos_1 : ∃ C > (0 : ℝ), ∀ (N : ℕ) (A : Finset ℕ) (_ : IsSumDistinctSet A N),
    N ≠ 0 → C * 2 ^ A.card < N := by
  sorry

/--
A finite set of real numbers is said to be sum-distinct if all the subset sums differ by
at least $1$.
-/
abbrev IsSumDistinctRealSet (A : Finset ℝ) (N : ℕ) : Prop :=
  ↑A ⊆ Set.Ioc (0 : ℝ) N ∧ (A.powerset : Set (Finset ℝ)).Pairwise fun S₁ S₂ =>
    1 ≤ dist (S₁.sum id) (S₂.sum id)

end Erdos1

theorem Erdos1.erdos_1.disproof : ¬ (type_of% @Erdos1.erdos_1) := by
  rintro ⟨C, hC, h⟩
  obtain ⟨n, r, a, hn, hr, hunit, hbal, hsmall⟩ :=
    Erdos1Counterexample.balanced_codes (C / 2) (by positivity)
  obtain ⟨B, hdet, hcyc, hgap⟩ :=
    Erdos1Counterexample.balanced_companion a hn hr hunit hbal
  have hdpos : 0 < B.det := by
    rw [hdet]
    exact_mod_cast (lt_trans Nat.zero_lt_one hr)
  obtain ⟨N, A, hN, hgood, hbound⟩ :=
    Erdos1Counterexample.realization (Nat.succ_pos n) B hdpos hcyc hgap
  have hratio : 2 * (B.det : ℝ) / (2 : ℝ) ^ (n + 1) < C := by
    rw [hdet]
    apply (div_lt_iff₀ (by positivity)).2
    push_cast
    nlinarith [hsmall]
  have hvalid : Erdos1.IsSumDistinctSet A N := hgood
  have hc := h N A hvalid hN
  have hb := mul_lt_mul_of_pos_right hratio
    (pow_pos (by norm_num : (0 : ℝ) < 2) A.card)
  exact (lt_irrefl (N : ℝ)) (hbound.trans (hb.trans hc))

