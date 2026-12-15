import FormalConjecturesUtil
import Submission.CardinalBound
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
  apply tendsto_div_log_of_card_le f
  intro n
  -- If the greatest uniform bound were not attained, it could be increased by one.
  obtain ⟨A, hA, hle⟩ : ∃ A : Finset ℕ, A.card = n ∧
      (∏ ⟨a, b⟩ ∈ A.offDiag, (a + b)).primeFactors.card ≤ f n := by
    by_contra! h
    have hsucc : f n + 1 ≤ f n := (hf n).2 (by
      change ∀ B : Finset ℕ, B.card = n →
        f n + 1 ≤ (∏ ⟨a, b⟩ ∈ B.offDiag, (a + b)).primeFactors.card
      intro B hB
      exact Nat.succ_le_of_lt (h B hB))
    omega
  calc
    n = A.card := hA.symm
    _ ≤ 20 * ((∏ ⟨a, b⟩ ∈ A.offDiag, (a + b)).primeFactors.card + 1) ^ 3 :=
      card_le_cubic_primeFactors A
    _ ≤ _ := by gcongr

end Erdos126

theorem Erdos126.erdos_126.disproof : ¬ (type_of% @Erdos126.erdos_126) := sorry
