import FormalConjecturesUtil
import Submission.Bound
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
  apply tendsto_of_sixth_power_bound
  intro n hn
  obtain ⟨A, hAn, hAp⟩ : ∃ A : Finset ℕ, A.card = n ∧ (sumPrimes A).card ≤ f n := by
    by_contra! h
    have h' : f n + 1 ≤ f n := (hf n).2 (show ∀ A : Finset ℕ, A.card = n →
        f n + 1 ≤ (sumPrimes A).card from fun A hA => h A hA)
    omega
  calc
    (n : ℝ) = A.card := by rw [hAn]
    _ ≤ 1 + 256 * ((sumPrimes A).card + 1 : ℝ)^6 := card_sumPrimes_bound A (hAn ▸ hn)
    _ ≤ _ := by gcongr

end Erdos126

theorem Erdos126.erdos_126.disproof : ¬ (type_of% @Erdos126.erdos_126) := sorry
