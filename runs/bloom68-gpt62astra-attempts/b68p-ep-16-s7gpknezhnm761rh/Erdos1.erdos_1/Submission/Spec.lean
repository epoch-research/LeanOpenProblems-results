import FormalConjecturesUtil
import Submission.SmallSlab
import Submission.Primitive
import Submission.Realize
import Submission.Binary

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
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (3/4 : ℝ)^k < C / 2 :=
    exists_pow_lt_of_lt_one (by linarith) (by norm_num)
  obtain ⟨n, D, hn, hs, hd, hsmall⟩ := DSS.smallSlab k
  obtain ⟨m, a, hm, ha, hrow⟩ := DSS.realizeRows hn D hd hs DSS.primitive_perturbation
  obtain ⟨N, A, hA, hN, hmax⟩ := DSS.binarySets a hm ha _ hrow
  have hdet : |(D.det : ℝ)| ≤ (3/4 : ℝ)^k := by
    simpa only [Rat.cast_abs, Rat.cast_pow, Rat.cast_div, Rat.cast_ofNat] using
      (Rat.cast_le (K := ℝ)).mpr hsmall
  have hK : 2 * |(D.det : ℝ)| ≤ C := by linarith
  exact (not_lt_of_ge (hmax.trans (mul_le_mul_of_nonneg_right hK (by positivity))))
    (hbound N A hA hN)
