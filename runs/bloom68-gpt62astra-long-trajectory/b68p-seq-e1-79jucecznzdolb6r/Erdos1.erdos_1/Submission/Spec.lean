import FormalConjecturesUtil
import Submission.Twin
import Submission.Compose
import Submission.Assemble
import Submission.Transfer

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
  rintro ⟨C, hC, bound⟩
  have hp : ∀ j : ℕ, DSS.Near (2 ^ j) := by
    intro j
    induction j with
    | zero => simpa using DSS.near_one
    | succ j ih => simpa only [pow_succ] using DSS.near_mul DSS.near_two ih
  obtain ⟨I, fI, K, hk, hb, hsmall⟩ := DSS.small_balanced hp (C / 4) (by positivity)
  obtain ⟨J, fJ, w, N, hN, hw, hinj, hcap⟩ := DSS.witness_of_balanced K hk hb
  -- An indexed row with injective subset sums has distinct, positive entries.
  have wi : Function.Injective w := by
    intro x y hxy
    apply Finset.singleton_inj.mp
    exact hinj (show ({x} : Finset J).sum w = ({y} : Finset J).sum w by simpa using hxy)
  let A := (Finset.univ : Finset J).image w
  have hc : A.card = Fintype.card J := by
    simp [A, Finset.card_image_of_injective _ wi]
  have ha : Erdos1.IsSumDistinctSet A N := by
    constructor
    · intro a h
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp h
      apply Finset.mem_Icc.mpr
      refine ⟨?_, hw j⟩
      by_contra! hz
      have he := hinj (show ({j} : Finset J).sum w = (∅ : Finset J).sum w by simp [show w j = 0 by omega])
      simp at he
    · intro ⟨s, hs⟩ ⟨t, ht⟩ he
      apply Subtype.ext
      change s.sum id = t.sum id at he
      obtain ⟨u, _, rfl⟩ := Finset.subset_image_iff.mp (Finset.mem_powerset.mp hs)
      obtain ⟨v, _, rfl⟩ := Finset.subset_image_iff.mp (Finset.mem_powerset.mp ht)
      simp only [Finset.sum_image wi.injOn, id_eq] at he
      exact congrArg (Finset.image w) (hinj he)
  have hbad := bound N A ha hN.ne'
  rw [hc] at hbad
  have hr : 4 * (K.index : ℝ) / 2 ^ Fintype.card I < C := by
    rw [mul_div_assoc]
    linarith only [hsmall]
  exact (not_lt_of_ge hcap) (hbad.trans' (mul_lt_mul_of_pos_right hr (by positivity)))
