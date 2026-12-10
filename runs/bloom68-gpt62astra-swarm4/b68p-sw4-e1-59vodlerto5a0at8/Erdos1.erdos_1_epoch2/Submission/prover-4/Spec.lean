import FormalConjecturesUtil
import Submission.TreeCore
import Submission.Cyclic
import Submission.LocalBlock
import Submission.Assembly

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
  apply E1Counter.disproof_of_blocks
  intro s Q _ hQ
  obtain ⟨L, B, hL, hB, hdens, hcore⟩ := E1Counter.exists_core (s + 6)
  have hc : E1Counter.Core ((s + 6 : ℕ) : ℤ) B := hcore
  have hc' : E1Counter.Core ((s : ℤ) + 6) B := by
    simpa only [Nat.cast_add, Nat.cast_ofNat] using hc
  obtain ⟨r, p, w, hp, hcop, hsize, hw, hperiod⟩ :=
    E1Counter.exists_cyclic_encoding hL B hB hdens Q hQ
  obtain ⟨c, hbound, hheight⟩ := E1Counter.localBlock hp B hc' w hw hperiod
  exact ⟨(r+1)*L, p, c, hp, hbound, hcop, hsize, hheight⟩
