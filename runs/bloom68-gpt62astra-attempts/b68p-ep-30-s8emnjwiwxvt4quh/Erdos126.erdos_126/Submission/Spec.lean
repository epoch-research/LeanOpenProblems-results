import FormalConjecturesUtil
import Submission.Counting
import Submission.Asymptotic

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
  apply E126.limit_of_poly
  intro n
  -- Otherwise `f n + 1` would also be a uniform lower bound at size `n`.
  obtain ⟨A, hcard, hcost⟩ : ∃ A : Finset ℕ, A.card = n ∧ (E126.sumSupport A).card ≤ f n := by
    by_contra! hn
    have hnext : f n + 1 ≤ f n := by
      apply (hf n).2
      intro A hA
      exact hn A hA
    omega
  calc
    n = A.card := hcard.symm
    _ ≤ _ := E126.card_le_poly A
    _ ≤ 257 + 2 * f n * (1 + 8 * (f n)^2) := by gcongr

end Erdos126

theorem Erdos126.erdos_126.disproof : ¬ (type_of% @Erdos126.erdos_126) := sorry
