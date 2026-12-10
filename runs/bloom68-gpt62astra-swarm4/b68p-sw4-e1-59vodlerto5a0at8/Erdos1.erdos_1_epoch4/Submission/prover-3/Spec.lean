import FormalConjecturesUtil
import Submission.PortRows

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
  obtain ⟨m, hm, hmC⟩ := exists_rat_btwn hC
  obtain ⟨d, k, N, b, hk, hN, hb, hr, hsmall⟩ :=
    Erdos1.Port.exists_dyadic_row m (by exact_mod_cast hm)
  obtain ⟨hcard, hset⟩ := Erdos1.Radix.runSet_of_noSmallRelation hk hb hr
  have hlow := h (2 ^ (k-1) * N) (Erdos1.Radix.runSet k b) hset (Nat.mul_ne_zero (by positivity) hN)
  rw [hcard] at hlow
  push_cast at hlow
  have hsmall' : (N : ℝ) < (m : ℝ) * (2 : ℝ) ^ (k*d) := by exact_mod_cast hsmall
  have hexp : (2 : ℝ)^((d+1)*k) = (2 : ℝ)^k * (2 : ℝ)^(k*d) := by
    rw [show (d+1)*k = k+k*d by ring, pow_add]
  have hup : (2 : ℝ)^(k-1)*(N : ℝ) ≤ C*(2 : ℝ)^((d+1)*k) := calc
    _ ≤ (2 : ℝ)^k * (N : ℝ) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.sub_le k 1)) (Nat.cast_nonneg _)
    _ ≤ (2 : ℝ)^k * ((m : ℝ)*(2 : ℝ)^(k*d)) :=
      mul_le_mul_of_nonneg_left hsmall'.le (by positivity)
    _ ≤ (2 : ℝ)^k * (C*(2 : ℝ)^(k*d)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hmC.le (by positivity)) (by positivity)
    _ = _ := by rw [hexp]; ring
  exact hlow.not_ge hup
