import FormalConjecturesUtil
import Submission.Blocks
import Submission.Amplify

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
  rintro ⟨C, hC, hbound⟩
  obtain ⟨n, w, N, hN, hw, hker, hsmall⟩ := Erdos1Flow.amplify Erdos1Flow.hasBlock C hC
  -- A difference of two binary inputs is a ternary vector.
  have hsums : Function.Injective (fun S : Finset (Fin n) => S.sum w) := by
    intro S T he
    change S.sum w = T.sum w at he
    let z (i : Fin n) : ℤ := (if i ∈ S then 1 else 0) - (if i ∈ T then 1 else 0)
    have hz (i : Fin n) : |z i| ≤ 1 := by
      by_cases hs : i ∈ S <;> by_cases ht : i ∈ T <;> simp [z, hs, ht]
    have hp (U : Finset (Fin n)) :
        (∑ i, (w i : ℤ) * (if i ∈ U then 1 else 0)) = ((U.sum w : ℕ) : ℤ) := by
      simp [mul_ite, Finset.sum_ite_mem]
    have hdot : (∑ i, (w i : ℤ) * z i) = 0 := by
      simp only [z, mul_sub, Finset.sum_sub_distrib, hp, he, sub_self]
    ext i
    have hi := hker z hz hdot i
    by_cases hs : i ∈ S <;> by_cases ht : i ∈ T <;> simp_all [z]
  have hw_inj : Function.Injective w := by
    intro i j hij
    have he : ({i} : Finset (Fin n)).sum w = ({j} : Finset (Fin n)).sum w := by simpa using hij
    simpa using hsums he
  let A := Finset.univ.image w
  have hcard : A.card = n := by simp [A, Finset.card_image_of_injective _ hw_inj]
  have hA : Erdos1.IsSumDistinctSet A N := by
    constructor
    · intro a ha
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
      exact Finset.mem_Icc.mpr (hw i)
    · rintro ⟨S, hS⟩ ⟨T, hT⟩ he
      change S.sum id = T.sum id at he
      obtain ⟨U, rfl⟩ := Finset.subset_univ_image_iff.mp (Finset.mem_powerset.mp hS)
      obtain ⟨V, rfl⟩ := Finset.subset_univ_image_iff.mp (Finset.mem_powerset.mp hT)
      have he' : U.sum w = V.sum w := by simpa only [Finset.sum_image hw_inj.injOn, id_eq] using he
      exact Subtype.ext (congrArg (Finset.image w) (hsums he'))
  have hlarge := hbound N A hA hN.ne'
  rw [hcard] at hlarge
  exact hlarge.not_ge hsmall
