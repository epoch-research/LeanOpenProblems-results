import FormalConjecturesUtil
import Submission.Asymptotics
import Submission.CardBound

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
  apply superlog_of_card_bound f
  intro n
  by_cases hall : ∀ A : Finset ℕ, A.card = n → (f n).succ ≤ (∏ ⟨a,b⟩ ∈ A.offDiag, (a+b)).primeFactors.card
  · have : (f n).succ ≤ f n := (hf n).2 hall
    omega
  · push Not at hall
    obtain ⟨A,rfl,hA⟩ := hall
    refine (univ_card_bound A).trans ?_
    gcongr
    exact Nat.le_of_lt_succ hA

end Erdos126

theorem Erdos126.erdos_126.disproof : ¬ (type_of% @Erdos126.erdos_126) := sorry
