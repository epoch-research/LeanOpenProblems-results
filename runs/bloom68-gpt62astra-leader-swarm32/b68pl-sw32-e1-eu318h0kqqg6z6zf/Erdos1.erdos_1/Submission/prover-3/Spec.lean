import FormalConjecturesUtil
import Submission.Matrices
import Submission.Transfer
import Submission.Stack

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
  obtain ⟨K, hK⟩ := exists_nat_gt (4 / C)
  obtain ⟨d, B, s, hb, hc, hKs, hD, hD'⟩ := Erdos1Construction.exists_matrix K
  have hs : 0 < s := lt_of_le_of_lt (Nat.cast_nonneg K) hKs
  obtain ⟨m, a, hm, ha, hbound, hsep⟩ := Erdos1Construction.transfer B s hs hc hb hD
  obtain ⟨A, hcard, hdist, hA⟩ := Erdos1Construction.digitStack a ha hsep
  rw [Fintype.card_fin] at hcard
  have hne : A.Nonempty := Finset.card_pos.mp (hcard.trans_gt (Nat.mul_pos (by omega) hm))
  let N := A.max' hne
  have hmem : N ∈ A := A.max'_mem _
  have hsubset : A ⊆ Finset.Icc 1 N := by
    intro n hn
    exact Finset.mem_Icc.mpr ⟨(hA n hn).1, A.le_max' n hn⟩
  have hlt := h N A ⟨hsubset, hdist⟩ (Nat.ne_of_gt (hA N hmem).1)
  obtain ⟨i, hi⟩ := (hA N hmem).2
  have hcoef : (2 : ℝ) * ((B.det / s : ℚ) : ℝ) ≤ C := by
    rw [Rat.cast_div, ← mul_div_assoc, div_le_iff₀ (by exact_mod_cast hs)]
    have h₁ : (B.det : ℝ) ≤ 2 := by exact_mod_cast hD'
    have h₂ : (K : ℝ) < (s : ℝ) := by exact_mod_cast hKs
    have h₃ := (div_lt_iff₀ hC).mp hK
    nlinarith [mul_lt_mul_of_pos_left h₂ hC]
  have hau : (a i : ℝ) < 2 * ((B.det / s : ℚ) : ℝ) * ((2:ℝ)^m)^d := by
    exact_mod_cast hbound i
  have hai : (↑((a i).toNat) : ℤ) = a i := Int.toNat_of_nonneg (ha i).le
  have hN : (N : ℝ) ≤ (a i : ℝ) * 2^m := by
    have hN' : (N : ℤ) ≤ a i * 2^m := by rw [← hai]; exact_mod_cast hi
    exact_mod_cast hN'
  rw [hcard, Nat.succ_mul, pow_add, Nat.mul_comm d m, pow_mul] at hlt
  have h' := mul_le_mul_of_nonneg_right hcoef (show 0 ≤ ((2:ℝ)^m)^d by positivity)
  have h'' := mul_lt_mul_of_pos_right (hau.trans_le h') (show 0 < (2:ℝ)^m by positivity)
  linarith
