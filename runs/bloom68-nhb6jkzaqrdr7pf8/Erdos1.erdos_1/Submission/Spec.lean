import FormalConjecturesUtil
import Submission.WBuf
import Submission.Bridge
import Submission.Telescope

/-!
# Erdős Problem 1

*Reference:* [erdosproblems.com/1](https://www.erdosproblems.com/1)
-/

open Filter

open scoped Topology Real BigOperators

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
  refine ⟨(1 : ℝ) / 32, by norm_num, fun N A hA hN => ?_⟩
  have hN_pos : 1 ≤ N := Nat.pos_of_ne_zero hN
  by_cases hcard : A.card < 3
  · have hpow : (2 : ℝ) ^ A.card ≤ (2 : ℝ) ^ 2 :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have hN_real : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_pos
    linarith
  · have hA_nonempty : A.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨g, hg_valid, hg_sum⟩ := exists_validGap_of_sumDistinct A N hA.1 hA.2 hA_nonempty
    set k := A.card - 1
    have hk : 2 ≤ k := by omega
    have hk_range : k + 1 = A.card := by omega
    have hW_le : W_buf (k - 1) 0 ≤ 1 + N := by
      have h1 := validGap_W_buf_le k hk g hg_valid
      rw [hk_range] at h1
      omega
    have hexp : 3 * 2 ^ (k - 1) ≤ 8 * W_buf (k - 1) 0 :=
      W_buf_exp_bound (k - 1) (by omega)
    have hpow_eq : A.card = (k - 1) + 2 := by omega
    have hnat_bound : 3 * 2 ^ A.card ≤ 64 * N := by
      rw [hpow_eq, pow_add]
      norm_num
      omega
    have hreal_bound : (3 : ℝ) * (2 : ℝ) ^ A.card ≤ 64 * (N : ℝ) := by
      exact_mod_cast hnat_bound
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ A.card := by positivity
    linarith

/--
A finite set of real numbers is said to be sum-distinct if all the subset sums differ by
at least $1$.
-/
abbrev IsSumDistinctRealSet (A : Finset ℝ) (N : ℕ) : Prop :=
  ↑A ⊆ Set.Ioc (0 : ℝ) N ∧ (A.powerset : Set (Finset ℝ)).Pairwise fun S₁ S₂ =>
    1 ≤ dist (S₁.sum id) (S₂.sum id)

end Erdos1

theorem Erdos1.erdos_1.disproof : ¬ (type_of% @Erdos1.erdos_1) := sorry
