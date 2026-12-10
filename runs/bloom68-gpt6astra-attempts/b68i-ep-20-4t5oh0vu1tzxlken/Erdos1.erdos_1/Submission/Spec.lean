import FormalConjecturesUtil
import Submission.Counterexample.Compact
import Submission.Counterexample.Realization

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
  obtain ⟨k, hk⟩ := exists_nat_gt (4 / C)
  obtain ⟨A, hcard, hsubset, hinjective⟩ :=
    Erdos1Counterexample.finite_set_realization k (Erdos1Counterexample.value_injective k)
  have hNpos : 0 < (Erdos1Counterexample.cubeSize k : ℝ) := by
    exact_mod_cast Erdos1Counterexample.cubeSize_pos k
  have hdepth : (4 : ℝ) < C * ((k : ℝ) + 4) := by
    have h := (div_lt_iff₀ hC).mp hk
    nlinarith
  have hratio : (Erdos1Counterexample.modulus k : ℝ) * ((k : ℝ) + 4) ≤
      2 * Erdos1Counterexample.cubeSize k := by
    exact_mod_cast Erdos1Counterexample.modulus_mul_depth_le k
  have hsmall : (2 : ℝ) * Erdos1Counterexample.modulus k <
      C * Erdos1Counterexample.cubeSize k := by
    apply (mul_lt_mul_iff_left₀ (show (0 : ℝ) < (k : ℝ) + 4 by positivity)).mp
    calc
      (2 * (Erdos1Counterexample.modulus k : ℝ)) * ((k : ℝ) + 4)
          ≤ 4 * Erdos1Counterexample.cubeSize k := by nlinarith [hratio]
      _ < (C * ((k : ℝ) + 4)) * Erdos1Counterexample.cubeSize k :=
        mul_lt_mul_of_pos_right hdepth hNpos
      _ = (C * Erdos1Counterexample.cubeSize k) * ((k : ℝ) + 4) := by ring
  have hpow : (Erdos1Counterexample.cubeSize k : ℝ) = (2 : ℝ) ^ A.card := by
    rw [hcard, Erdos1Counterexample.cubeSize_eq_pow]
    norm_cast
  have hnonzero : 2 * Erdos1Counterexample.modulus k ≠ 0 := by
    exact ne_of_gt (Nat.mul_pos (by decide) (Erdos1Counterexample.modulus_pos k))
  have hlarge := hbound (2 * Erdos1Counterexample.modulus k) A
    ⟨hsubset, hinjective⟩ hnonzero
  push_cast at hlarge
  rw [← hpow] at hlarge
  exact (not_lt_of_gt hsmall) hlarge
