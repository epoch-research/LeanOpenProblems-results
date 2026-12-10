import FormalConjecturesUtil
import Submission.Cardinality
import Submission.CubicLimit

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
  apply Erdos126Aux.cubic_limit
  intro n
  -- If every prime support had size strictly greater than `f n`, then
  -- `f n + 1` would itself be a universal lower bound, contradicting maximality.
  obtain ⟨A, hA, hcost⟩ : ∃ A : Finset ℕ, A.card = n ∧
      (Erdos126Aux.sumProduct A).primeFactors.card ≤ f n := by
    by_contra! h
    have hbad : f n + 1 ≤ f n := (hf n).2 (by
      intro A hA
      exact h A hA)
    omega
  calc
    n = A.card := hA.symm
    _ ≤ 64 * ((Erdos126Aux.sumProduct A).primeFactors.card + 1)^3 := Erdos126Aux.card_le_cubic A
    _ ≤ _ := by gcongr

end Erdos126

theorem Erdos126.erdos_126.disproof : ¬ (type_of% @Erdos126.erdos_126) := sorry
