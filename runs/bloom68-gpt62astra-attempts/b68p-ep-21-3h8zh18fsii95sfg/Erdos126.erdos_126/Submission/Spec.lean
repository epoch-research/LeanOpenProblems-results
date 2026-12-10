import FormalConjecturesUtil
import Submission.PairSumBound

/-!
# Erdős Problem 126

*Reference:* [erdosproblems.com/126](https://www.erdosproblems.com/126)
-/

open Filter

namespace Erdos126

def IsMaximalAddFactorsCard (f : ℕ → ℕ) : Prop := ∀ n,
    IsGreatest
      { m | ∀ (A : Finset ℕ), A.card = n →
        m ≤ (∏ ⟨a, b⟩ ∈ A.offDiag, (a + b)).primeFactors.card}
      (f n)

/--
Let $f(n)$ be maximal such that if $A\subseteq\mathbb{N}$ has $|A| = n$ then
$\prod_{a\neq b\in A}(a + b)$ has at least $f(n)$ distinct prime factors.
Is it true that $\frac{f(n)}{\log n} \to\infty$?
-/
theorem erdos_126 : ∀ (f : ℕ → ℕ), IsMaximalAddFactorsCard f →
    Tendsto (fun n => f n / Real.log n) atTop atTop := by
  intro f hf
  apply PairSumBound.polynomial_limit
  intro n
  classical
  have h : ¬∀ A : Finset ℕ, A.card = n →
      f n + 1 ≤ (∏ i ∈ A.offDiag, (i.1 + i.2)).primeFactors.card :=
    fun ha => Nat.not_succ_le_self _ ((hf n).2 ha)
  push Not at h
  obtain ⟨A, hA, hp⟩ := h
  calc n = A.card := hA.symm
       _ ≤ 6 * ((∏ i ∈ A.offDiag, (i.1 + i.2)).primeFactors.card + 2)^5 :=
         PairSumBound.prime_count_bound A
       _ ≤ _ := by gcongr; omega

end Erdos126

theorem Erdos126.erdos_126.disproof : ¬ (type_of% @Erdos126.erdos_126) := sorry
