import FormalConjecturesUtil
import Submission.Core
import Submission.Graph
import Submission.Outer
import Submission.Bridge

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
  have blocks : ∀ H M : ℕ, 0 < M → ∃ B : E1.Block H, Nat.Coprime B.p M := by
    intro H M hM
    obtain ⟨G⟩ := E1.graph_exists H
    exact E1.block_of_inner (E1.inner_of_graph G) M hM
  obtain ⟨m, N, v, hN, hsmall, hub, hdet⟩ := E1.outer_small_of_blocks blocks C hC
  obtain ⟨A, hcard, hset⟩ : ∃ A : Finset ℕ, A.card = m ∧ Erdos1.IsSumDistinctSet A N :=
    E1.finset_of_signed v hdet hub
  have hlt := h N A hset hN.ne'
  rw [hcard] at hlt
  exact hsmall.not_gt hlt
