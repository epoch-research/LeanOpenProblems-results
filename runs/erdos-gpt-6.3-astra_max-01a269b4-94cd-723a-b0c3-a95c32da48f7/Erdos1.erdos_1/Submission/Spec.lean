import FormalConjecturesUtil
import Submission.Encoding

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
  obtain ⟨r, hr⟩ := exists_nat_gt (1 / C)
  obtain ⟨N, A, hN, hA, hd, hsize⟩ := Erdos1.small_set r
  have hset : Erdos1.IsSumDistinctSet A N := by
    refine ⟨hA, ?_⟩
    intro S T he
    exact Subtype.ext (hd S.val T.val (Finset.mem_powerset.mp S.property)
      (Finset.mem_powerset.mp T.property) he)
  have hle : (r : ℝ) * N ≤ 2 ^ A.card := by exact_mod_cast hsize
  apply (h N A hset hN).not_ge
  calc
    (N : ℝ) ≤ r * C * N := le_mul_of_one_le_left (by positivity) ((div_lt_iff₀ hC).mp hr).le
    _ = C * (r * N) := by ring
    _ ≤ C * 2 ^ A.card := mul_le_mul_of_nonneg_left hle hC.le
