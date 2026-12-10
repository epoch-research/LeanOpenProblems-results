import FormalConjecturesUtil
import Submission.Guard
import Submission.CycleDet
import Submission.Frames
import Submission.Transfer
import Submission.Digits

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
  obtain ⟨e, he₀, heC⟩ := exists_rat_btwn hC
  have he : 0 < e := by exact_mod_cast he₀
  obtain ⟨n, M, p, h, hgood, hheight, hh, hd, hratio⟩ :=
    Guarded.small_frame Guarded.cycle_guard Guarded.cycle_det Guarded.cycle_colsum e he
  obtain ⟨l, a, hl, ha, hker⟩ := Guarded.frame_digits M p h hgood hheight hh hd e hratio
  obtain ⟨N, A, hN, hIcc, hinj, hsmall⟩ := Guarded.binary_set p hl a e ha hker
  have hA : Erdos1.IsSumDistinctSet A N := ⟨hIcc, Set.injOn_iff_injective.mp hinj⟩
  have hsmall' : (N : ℝ) < (e : ℝ) * 2^A.card := by exact_mod_cast hsmall
  exact (hbound N A hA hN).not_ge (hsmall'.trans (mul_lt_mul_of_pos_right heC (by positivity))).le
