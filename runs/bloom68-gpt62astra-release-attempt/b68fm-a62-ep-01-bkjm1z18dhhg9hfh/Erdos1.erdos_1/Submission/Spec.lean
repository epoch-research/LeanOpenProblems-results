import FormalConjecturesUtil
import Submission.SmallLattice
import Submission.Encoding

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
  obtain ⟨n, M, hd, hsmall, hfree⟩ := HaarCube.small_lattice (C / 4) (by positivity)
  obtain ⟨N, A, hsub, hinj, hn, hbound⟩ := HaarCube.lattice_witness M hd hfree
  have hstrict := h N A ⟨hsub, hinj⟩ hn
  have hreal : (N : ℝ) * 2 ^ n ≤ 4 * (M.det.natAbs : ℝ) * 2 ^ A.card := by
    exact_mod_cast hbound
  have hmul : 4 * (M.det.natAbs : ℝ) ≤ C * 2 ^ n := by linarith only [hsmall]
  have hupper : (N : ℝ) * 2 ^ n ≤ (C * 2 ^ A.card) * 2 ^ n := calc
    _ ≤ _ := hreal
    _ ≤ (C * 2 ^ n) * 2 ^ A.card := mul_le_mul_of_nonneg_right hmul (by positivity)
    _ = _ := by ring
  exact (not_lt_of_ge (le_of_mul_le_mul_right hupper (by positivity))) hstrict
