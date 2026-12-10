import FormalConjecturesUtil
import Submission.HighChance
import Submission.Potential
import Submission.Carry
import Submission.Flow
import Submission.BinarySet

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
  rintro ⟨c, hc, bound⟩
  have hd : 0 < c / 2 := half_pos hc
  obtain ⟨W, S, hfail⟩ := E1.highChance (c / 2) hd
  obtain ⟨h, P, hcost⟩ := E1.smallPot W S (c / 2) hd
  obtain ⟨A, hcard, hsub, hinj⟩ := E1.makeSet P (by
    intro z v hz hv heq
    obtain ⟨carry, hroot, hrows⟩ := E1.carries P z v heq
    exact E1.flow_zero W h z v carry hz hv hrows hroot)
  have hN : P.M + 4 * P.C ≠ 0 := by have := P.Mpos; omega
  have hlo := bound (P.M + 4 * P.C) A ⟨hsub, hinj⟩ hN
  rw [hcard] at hlo
  push_cast at hlo
  have hi : ((P.M : ℝ) + 4 * P.C) / 2 ^ (W.k * (h + 1)) < c := by linarith
  exact (not_lt_of_ge hlo.le) ((div_lt_iff₀ (by positivity)).mp hi)
