import FormalConjecturesUtil
import Submission.Construction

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
  rintro ⟨C, hC, hbound⟩
  obtain ⟨k, hk⟩ := exists_nat_gt (8 / C)
  obtain ⟨N, A, hN, hsub, hinj, hsmall⟩ := E1Construction.witness k
  have hbig := hbound N A ⟨hsub, hinj⟩ hN.ne'
  have hupper : ((k : ℝ) + 4) * N ≤ 8 * (2 : ℝ)^A.card := by exact_mod_cast hsmall
  have hscale : 8 ≤ ((k : ℝ) + 4) * C := by
    linarith only [(div_lt_iff₀ hC).mp hk, hC]
  apply (not_lt_of_ge hupper)
  calc
    8 * (2 : ℝ)^A.card ≤ (((k : ℝ) + 4) * C) * 2^A.card :=
      mul_le_mul_of_nonneg_right hscale (by positivity)
    _ = ((k : ℝ) + 4) * (C * 2^A.card) := mul_assoc _ _ _
    _ < ((k : ℝ) + 4) * N := mul_lt_mul_of_pos_left hbig (by positivity)
