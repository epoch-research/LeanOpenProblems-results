import FormalConjecturesUtil
import Submission.Compression
import Submission.Fibers
import Submission.Padding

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
  -- Padding a switch of modulus q and cube size B gives 2n digits at most 3qB.
  -- The asserted bound would therefore give q/B ≥ C/3 for every switch.
  apply Erdos1Switch.no_positive_rate (C / 3) (by positivity)
  intro ι inst c
  let n := Fintype.card ι
  obtain ⟨A, hsize, hsub, hinj⟩ := Erdos1Switch.pad c.q c.odd.pos c.w (Erdos1Switch.code_inj c)
  have hn : 0 < 3 * c.q * 2 ^ n := by have := c.odd.pos; positivity
  have hb := hbound (3 * c.q * 2 ^ n) A ⟨hsub, hinj⟩ hn.ne'
  have hp : 0 < (2 : ℝ) ^ n := by positivity
  have hprod : (C * 2 ^ n) * 2 ^ n < (3 * (c.q : ℝ)) * 2 ^ n := by
    rw [hsize, pow_add] at hb
    push_cast at hb
    simpa only [n, mul_assoc] using hb
  have hsmall := (mul_lt_mul_iff_left₀ hp).mp hprod
  change C / 3 ≤ (c.q : ℝ) / 2 ^ n
  apply (le_div_iff₀ hp).mpr
  linarith
