import FormalConjecturesUtil
import Submission.Cardinality
import Submission.Limit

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
  apply Erdos126Aux.tendsto_div_log_atTop_of_polynomial_bound f
  intro n
  have hattained : ∃ A : Finset ℕ, A.card = n ∧
      (∏ ⟨a, b⟩ ∈ A.offDiag, (a + b)).primeFactors.card = f n := by
    by_contra h
    have hnext : f n + 1 ∈
        {m | ∀ A : Finset ℕ, A.card = n →
          m ≤ (∏ ⟨a, b⟩ ∈ A.offDiag, (a + b)).primeFactors.card} := by
      intro A hA
      have hle := (hf n).1 A hA
      have hne : (∏ ⟨a, b⟩ ∈ A.offDiag, (a + b)).primeFactors.card ≠ f n := by
        intro heq
        exact h ⟨A, hA, heq⟩
      omega
    have hbad := (hf n).2 hnext
    omega
  obtain ⟨A, hcard, hcost⟩ := hattained
  simpa only [hcard, hcost] using Erdos126Aux.card_le_sum_primeFactors_polynomial A

end Erdos126

theorem Erdos126.erdos_126.disproof : ¬ (type_of% @Erdos126.erdos_126) := sorry
