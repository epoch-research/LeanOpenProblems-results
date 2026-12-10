import FormalConjecturesUtil
import Submission.E1Inject
import Submission.E1RowBounds
import Submission.E1Positive
import Submission.E1Params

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
  rintro ⟨C, hC, hc⟩
  obtain ⟨k, hk⟩ := exists_nat_gt ((70 : ℝ) / C)
  let M := k + 33
  have hM : 33 ≤ M := by dsimp [M]; omega
  have hm : 2 ≤ M := by omega
  have hmpos : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hkM : (k : ℝ) ≤ M := by exact_mod_cast (show k ≤ M by dsimp [M]; omega)
  have hscale : (70 : ℝ) < (M : ℝ) * C := (div_lt_iff₀ hC).mp (hk.trans_le hkM)
  obtain ⟨p⟩ := SumDistinctCycle.params_exist hm
  obtain ⟨N, A, hNZ, hcard, hsub, hinj, hbound⟩ :=
    SumDistinctCycle.positive_row (SumDistinctCycle.positions p) (SumDistinctCycle.weight p)
      M hm (SumDistinctCycle.mod_le_count hM p) (SumDistinctCycle.weight_dvd p)
      (SumDistinctCycle.weights_bound hm p) (SumDistinctCycle.row_injective hm p)
  have hcon := hc N A ⟨hsub, hinj⟩ hNZ
  rw [← hcard] at hbound
  have ht : (M : ℝ) * N ≤ 70 * (2 : ℝ) ^ A.card := by exact_mod_cast hbound
  have hlt : 70 * (2 : ℝ) ^ A.card < (M : ℝ) * N := calc
    _ < ((M : ℝ) * C) * 2 ^ A.card := mul_lt_mul_of_pos_right hscale (by positivity)
    _ = (M : ℝ) * (C * 2 ^ A.card) := mul_assoc _ _ _
    _ < (M : ℝ) * N := mul_lt_mul_of_pos_left hcon hmpos
  exact hlt.not_ge ht
