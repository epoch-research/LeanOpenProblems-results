import FormalConjecturesUtil
import Submission.FinalBound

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
  apply Erdos126Aux.tendsto_div_log_of_cubic_bound f
  intro n
  have hex : ∃ m, ∃ A : Finset ℕ, A.card = n ∧
      (Erdos126Aux.offDiagSumProduct A).primeFactors.card = m :=
    ⟨_, Finset.range n, Finset.card_range n, rfl⟩
  obtain ⟨A, hA, hAm⟩ := Nat.find_spec hex
  have hmin : Nat.find hex ≤ f n := (hf n).2 (by
    intro B hB
    exact Nat.find_min' hex ⟨B, hB, rfl⟩)
  have hmax : f n ≤ Nat.find hex := by
    rw [← hAm]
    exact (hf n).1 A hA
  have heq : Nat.find hex = f n := le_antisymm hmin hmax
  simpa only [hA, hAm, heq] using Erdos126Aux.finset_card_bound A

end Erdos126

theorem Erdos126.erdos_126.disproof : ¬ (type_of% @Erdos126.erdos_126) := sorry
