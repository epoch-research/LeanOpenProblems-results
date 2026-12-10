import FormalConjecturesUtil
import Submission.Bound
import Submission.Asymptotics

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
  classical
  intro f hf
  apply SumPrime.ratio_log_tendsto_of_polynomial_bound
    f ((2 : ℝ) ^ 21) 9 (by norm_num) (by decide)
  intro n
  have hattained : ∃ A : Finset ℕ, A.card = n ∧
      (SumPrime.pairProduct A).primeFactors.card = f n := by
    by_contra hnone
    have hnext : ∀ A : Finset ℕ, A.card = n →
        f n + 1 ≤ (∏ ⟨a, b⟩ ∈ A.offDiag, (a + b)).primeFactors.card := by
      intro A hA
      have hlower := (hf n).1 A hA
      have hne : (SumPrime.pairProduct A).primeFactors.card ≠ f n := by
        intro heq
        exact hnone ⟨A, hA, heq⟩
      change f n ≤ (SumPrime.pairProduct A).primeFactors.card at hlower
      change f n + 1 ≤ (SumPrime.pairProduct A).primeFactors.card
      omega
    have hbad : f n + 1 ≤ f n := (hf n).2 hnext
    omega
  obtain ⟨A, hcard, hval⟩ := hattained
  simpa only [hcard, hval] using SumPrime.card_le_polynomial_primeFactors A

end Erdos126

theorem Erdos126.erdos_126.disproof : ¬ (type_of% @Erdos126.erdos_126) := sorry
