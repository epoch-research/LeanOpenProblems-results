import FormalConjecturesUtil
import Submission.Codes
import Submission.ModularWeakLift
import Submission.NoUniformBound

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
  classical
  apply NoUniformBound.of_nat_family Erdos1.IsSumDistinctSet 4
  intro k
  obtain ⟨I, fi, q, w, _hc, hq, _hw, hratio, hcode⟩ :=
    Erdos1.Carry.modular_codes k
  letI : Fintype I := fi
  obtain ⟨N, A, hN, hcard, hbound, hsub, hinj⟩ :=
    ModularWeakLift.lift_quantitative hq w hcode
  refine ⟨N, A, ⟨hsub, hinj⟩, ne_of_gt hN, ?_⟩
  calc
    k * N ≤ k * (2 * q * 2 ^ Fintype.card I) := Nat.mul_le_mul_left k hbound
    _ = 2 * (k * q) * 2 ^ Fintype.card I := by ring
    _ ≤ 2 * (2 * 2 ^ Fintype.card I) * 2 ^ Fintype.card I :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hratio)
    _ = 4 * 2 ^ A.card := by
      rw [hcard, mul_comm 2 (Fintype.card I), pow_mul]
      ring
