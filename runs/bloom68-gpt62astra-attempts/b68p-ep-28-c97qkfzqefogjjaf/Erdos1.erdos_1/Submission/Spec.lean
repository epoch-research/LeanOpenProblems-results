import FormalConjecturesUtil
import Submission.Blocks
import Submission.FiniteLift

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
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (show 0 < C / 4 by positivity)
    (by norm_num : (23 / 24 : ℝ) < 1)
  obtain ⟨ι, _, e, he, hrate⟩ := DSS.many_blocks k
  obtain ⟨A, N, hA, hN, hsize⟩ := DSS.finite_lift e he
  have hupper : (N : ℝ) ≤ 4 * DSS.ratio e * 2 ^ A.card := by
    have hsize' : (N : ℝ) * 2 ^ Fintype.card ι ≤
        4 * (Fintype.card e.G : ℝ) * 2 ^ A.card := by exact_mod_cast hsize
    have hdiv := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ Fintype.card ι)).mpr hsize'
    unfold DSS.ratio
    exact hdiv.trans_eq (by ring)
  have hsmall : 4 * DSS.ratio e < C := by linarith [hrate.trans_lt hk]
  exact (not_le_of_gt (h N A hA hN.ne'))
    (hupper.trans (mul_le_mul_of_nonneg_right hsmall.le (by positivity)))
