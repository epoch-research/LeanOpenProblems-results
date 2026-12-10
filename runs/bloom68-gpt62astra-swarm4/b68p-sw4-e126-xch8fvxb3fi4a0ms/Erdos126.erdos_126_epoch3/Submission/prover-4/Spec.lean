import FormalConjecturesUtil
import Submission.Bridge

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
  apply E126.limit_of_card_le
  intro n
  have hmin : ∃ A : Finset ℕ, A.card = n ∧ (E126.pairProduct A).primeFactors.card ≤ f n := by
    by_contra! h
    have hmore : ∀ A : Finset ℕ, A.card = n → f n + 1 ≤ (E126.pairProduct A).primeFactors.card := h
    have hsucc : f n + 1 ≤ f n := (hf n).2 hmore
    omega
  obtain ⟨A, rfl, hA⟩ := hmin
  exact (E126.card_le_count A).trans (by gcongr)

end Erdos126

theorem Erdos126.erdos_126.disproof : ¬ (type_of% @Erdos126.erdos_126) := sorry
