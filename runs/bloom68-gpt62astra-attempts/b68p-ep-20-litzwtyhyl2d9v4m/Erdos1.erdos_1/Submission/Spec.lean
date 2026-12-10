import FormalConjecturesUtil
import Submission.WalkCarry
import Submission.WalkMix
import Submission.WalkSet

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
  obtain ⟨s, hs⟩ := pow_unbounded_of_one_lt (1 / C) (by norm_num : (1 : ℝ) < 2)
  have hs' := (div_lt_iff₀ hC).mp hs
  have hscale : 2 ≤ C * 2 ^ (s + 1) := by rw [pow_succ]; linarith
  obtain ⟨k, l, hl, hsmall⟩ := SumDistinctWalk.exists_mixed (2 ^ (s + 1))
  obtain ⟨A, hcard, hsub, hinj⟩ := SumDistinctWalk.exists_dissociated
    (SumDistinctWalk.weight l) (SumDistinctWalk.coeff_zero_pos l) (SumDistinctWalk.weight_le l)
    (SumDistinctWalk.charge_of_good hl) (s + 1) (Nat.succ_pos _)
  let N := 2 ^ (s + 1) * SumDistinctWalk.coeff l 0 + 2 ^ l.length
  have hN : N ≠ 0 := by dsimp [N]; positivity
  have hlt := h N A ⟨hsub, hinj⟩ hN
  have hbound : (N : ℝ) ≤ 2 * (2 : ℝ) ^ l.length := by
    have : N ≤ 2 * 2 ^ l.length := by dsimp [N]; omega
    exact_mod_cast this
  have hright := mul_le_mul_of_nonneg_right hscale (by positivity : 0 ≤ (2 : ℝ) ^ l.length)
  rw [hcard, pow_add] at hlt
  linarith
