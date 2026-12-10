import FormalConjecturesUtil
import Submission.Iteration
import Submission.Projection
import Submission.Triangularize
import Submission.Transfer
import Submission.BinaryTracks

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

open Erdos1.Construction in
theorem Erdos1.erdos_1.disproof : ¬ (type_of% @Erdos1.erdos_1) := by
  rintro ⟨C, hC, hbound⟩
  -- Each block lift reduces the allowed ratio det(B) / columnSum(B).
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hC (by norm_num : (3/4 : ℝ) < 1)
  obtain ⟨m, B, c, hm, hB, hBc, hc, hdB, hr⟩ := iterated n
  cases m with
  | zero => omega
  | succ d =>
    -- On the sum-zero hyperplane the projected determinant is exactly that ratio.
    obtain ⟨M, hM, he⟩ := project_matrix B hB hBc
    rw [he] at hdB hr
    have hp := pos_of_mul_pos_right hdB hc.le
    have hs : M.det ≤ (3/4 : ℚ)^n :=
      (mul_le_mul_iff_right₀ hc).mp (hr.trans_eq (mul_comm _ _))
    obtain ⟨T, htri, habs, hT⟩ := triangularize M hp.ne' hM
    rw [abs_of_pos hp] at habs
    have ht : T.det ≠ 0 := abs_pos.mp (habs.symm ▸ hp)
    have hK : ((|T.det| : ℚ) : ℝ) < C := by
      rw [habs]
      apply lt_of_le_of_lt _ hn
      simpa using (Rat.cast_le (K := ℝ)).2 hs
    -- Perturb a large multiple of the triangular basis to get an integer
    -- kernel with no relations in the open cube of radius 2^k.
    obtain ⟨k, hk, a, ha, hsize⟩ := tracks_of_triangular (by omega) T htri ht hT C hK
    -- Expand each of the d+1 coordinates into k binary places.
    obtain ⟨N, A, hN, hmem, hinj, hcard, hmax⟩ :=
      binary_tracks (by omega) hk a ha _ hsize
    apply (hbound N A ⟨hmem, hinj⟩ hN).not_gt
    calc (N : ℝ) < 2^k * (C * (2^k)^d) := hmax
      _ = C * 2^A.card := by rw [hcard, Nat.mul_comm, pow_mul, pow_succ]; ring
