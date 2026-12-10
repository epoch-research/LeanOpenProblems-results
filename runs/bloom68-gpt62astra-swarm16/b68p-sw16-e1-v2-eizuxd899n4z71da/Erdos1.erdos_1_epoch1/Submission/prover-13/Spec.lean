import FormalConjecturesUtil
import Submission.Iteration
import Submission.ExtractAnchor
import Submission.RowOfAnchor
import Submission.DyadicPack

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
  rintro ⟨C, hC, hlower⟩
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hC (by norm_num : (3/4:ℝ) < 1)
  obtain ⟨I, _, _, s, hs⟩ := CyclicPack.Stage.small_stage n
  obtain ⟨d, A, hA, hcol, ⟨L, hL⟩, hsep⟩ :=
    CyclicPack.extractAnchor s.a s.A s.h s.det_ne s.columnSum s.short
  have hdens : ((|A.det|/s.h : ℚ) : ℝ) < C := by
    rw [hA]
    apply lt_of_le_of_lt _ hn
    have hz : (s.density : ℝ) ≤ (((3/4:ℚ)^n):ℝ) := (Rat.cast_le (K := ℝ)).2 hs
    simpa [CyclicPack.Stage.density] using hz
  obtain ⟨l, hl, a, hsize, hsepa⟩ :=
    CyclicPack.row_of_anchor A s.h s.hpos hcol L hL hsep C hdens
  obtain ⟨N, B, hN, hB, hNB⟩ :=
    CyclicPack.dyadicPack (Nat.succ_pos d) hl a (by simpa using hsize) hsepa
  exact (hlower N B hB hN).not_ge hNB
