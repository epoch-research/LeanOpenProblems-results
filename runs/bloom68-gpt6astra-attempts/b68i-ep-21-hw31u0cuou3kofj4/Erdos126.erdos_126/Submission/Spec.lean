import FormalConjecturesUtil
import Submission.Bound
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
  apply polynomial_card_bound_tendsto f
  intro n
  have hex : ∃ k : ℕ, ∃ A : Finset ℕ, A.card = n ∧
      (∏ ⟨a, b⟩ ∈ A.offDiag, (a + b)).primeFactors.card = k :=
    ⟨_, Finset.range n, Finset.card_range n, rfl⟩
  obtain ⟨A, hA, hcount⟩ := Nat.find_spec hex
  have hminimum : ∀ B : Finset ℕ, B.card = n →
      Nat.find hex ≤ (∏ ⟨a, b⟩ ∈ B.offDiag, (a + b)).primeFactors.card := by
    intro B hB
    exact Nat.find_min' hex ⟨B, hB, rfl⟩
  have hminle : Nat.find hex ≤ f n := (hf n).2 hminimum
  have hfle : f n ≤ Nat.find hex := by
    rw [← hcount]
    exact (hf n).1 A hA
  have hcount' : (∏ ⟨a, b⟩ ∈ A.offDiag, (a + b)).primeFactors.card = f n :=
    hcount.trans (Nat.le_antisymm hminle hfle)
  simpa only [hA, hcount'] using card_le_primeFactors_polynomial A

end Erdos126

theorem Erdos126.erdos_126.disproof : ¬ (type_of% @Erdos126.erdos_126) := sorry
