import FormalConjecturesUtil
import Submission.Contraction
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
  rintro ⟨C, hC, hbound⟩
  -- Starting with one weight, iterate the coprime block construction to make
  -- the ratio of the maximum weight to the number of subset sums arbitrarily small.
  have families (k : ℕ) : DSS.Small ((15 / 16 : ℝ) ^ k) := by
    induction k with
    | zero =>
      refine ⟨1, by decide, fun _ => (1 : ℤ), ?_, ?_⟩
      · intro z _ hz i
        rw [Subsingleton.elim i (0 : Fin 1)]
        simpa only [Fin.sum_univ_one, mul_one] using hz
      · intro i
        norm_num
    | succ k ih =>
      rw [pow_succ']
      exact DSS.small_contract (by positivity) ih
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hC (by norm_num : (15 / 16 : ℝ) < 1)
  obtain ⟨n, hn, w, hw, hmag⟩ := families k
  obtain ⟨N, A, hc, hN, hmax, hsub, hinj⟩ := DSS.free_to_finset hn w hw _ hmag
  have hstrict := hbound N A ⟨hsub, hinj⟩ hN
  rw [hc] at hstrict
  exact (not_lt_of_ge hmax) (hstrict.trans' (mul_lt_mul_of_pos_right hk (by positivity)))
