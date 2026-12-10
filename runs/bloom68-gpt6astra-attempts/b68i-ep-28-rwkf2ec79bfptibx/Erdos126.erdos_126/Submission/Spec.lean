import FormalConjecturesUtil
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
  intro f hf
  apply Erdos126Aux.ratio_tendsto_of_cubic_bound f
  intro n
  have hatt : ∃ A : Finset ℕ, A.card = n ∧
      (∏ ⟨a, b⟩ ∈ A.offDiag, (a + b)).primeFactors.card = f n := by
    by_contra h
    have hstrict : ∀ A : Finset ℕ, A.card = n →
        f n + 1 ≤ (∏ ⟨a, b⟩ ∈ A.offDiag, (a + b)).primeFactors.card := by
      intro A hA
      have hle := (hf n).1 A hA
      have hne : (∏ ⟨a, b⟩ ∈ A.offDiag, (a + b)).primeFactors.card ≠ f n :=
        fun he => h ⟨A, hA, he⟩
      omega
    have hbad : f n + 1 ≤ f n := (hf n).2 hstrict
    omega
  obtain ⟨A, hA, hr⟩ := hatt
  have hbound : A.card ≤
      16 * (∏ ⟨a, b⟩ ∈ A.offDiag, (a + b)).primeFactors.card ^ 3 + 2 :=
    Erdos126Aux.natural_card_bound A
  simpa only [hA, hr] using hbound

end Erdos126

theorem Erdos126.erdos_126.disproof : ¬ (type_of% @Erdos126.erdos_126) := sorry
