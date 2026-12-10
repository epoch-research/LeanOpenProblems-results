import FormalConjecturesUtil
import Submission.Cardinality
import Submission.Growth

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
  apply limit_of_card_bound f
  intro n
  let c (A : Finset ℕ) := (∏ z ∈ A.offDiag, (z.1 + z.2)).primeFactors.card
  -- Since `f n` is greatest, `f n + 1` cannot be a uniform lower bound.
  have hn : ¬ ∀ A : Finset ℕ, A.card = n → f n + 1 ≤ c A := by
    intro h
    have hle : f n + 1 ≤ f n := (hf n).2 h
    omega
  push Not at hn
  obtain ⟨A, hcard, hlt⟩ := hn
  have hle : f n ≤ c A := (hf n).1 A hcard
  have heq : c A = f n := by omega
  have h : A.card ≤ 2 * c A * (1 + 8 * (c A)^2) + 2 := cardinality_bound A
  simpa only [hcard, heq] using h

end Erdos126

theorem Erdos126.erdos_126.disproof : ¬ (type_of% @Erdos126.erdos_126) := sorry
