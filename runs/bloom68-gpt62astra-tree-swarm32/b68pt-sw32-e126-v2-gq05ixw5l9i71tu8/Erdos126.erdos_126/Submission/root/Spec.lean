import FormalConjecturesUtil
import Submission.Result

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
  apply limit_of_cube_bound
  filter_upwards [Filter.eventually_ge_atTop 258] with n hn
  obtain ⟨A, hA, heq⟩ : ∃ A : Finset ℕ, A.card = n ∧ (primes A).card = f n := by
    by_contra! h
    have h₁ : f n + 1 ≤ f n := (hf n).2 (show f n + 1 ∈ _ from by
      intro A hA
      have hlo := (hf n).1 A hA
      change f n ≤ (primes A).card at hlo
      change f n + 1 ≤ (primes A).card
      have := h A hA
      omega)
    omega
  have := card_bound A (hA ▸ hn)
  rwa [hA, heq] at this

end Erdos126

theorem Erdos126.erdos_126.disproof : ¬ (type_of% @Erdos126.erdos_126) := sorry
