import FormalConjecturesUtil
import Submission.CardinalityBound
import Submission.PolynomialLimit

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
  refine Erdos126Limit.maximal_ratio_tendsto_of_shifted_card_bound
    (fun A : Finset ℕ => (∏ ⟨a, b⟩ ∈ A.offDiag, (a + b)).primeFactors.card)
    6 2 2 5 ?_ f ?_
  · intro A
    simpa only [Nat.add_comm 2] using Erdos126Cardinality.card_bound A
  · exact hf

end Erdos126

theorem Erdos126.erdos_126.disproof : ¬ (type_of% @Erdos126.erdos_126) := sorry
