import FormalConjecturesUtil
import Submission.Minimum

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

/-- The greatest universal lower bound is the attained minimum. -/
theorem isMaximalAddFactorsCard_iff (f : ℕ → ℕ) :
    IsMaximalAddFactorsCard f ↔ f = Aux.minSumPrimeCount := by
  constructor
  · intro hf
    funext n
    exact (hf n).unique (Aux.minSumPrimeCount_isGreatest n)
  · rintro rfl n
    exact Aux.minSumPrimeCount_isGreatest n

/-- In particular, the hypothesis on the extremal function is not vacuous. -/
theorem exists_unique_isMaximalAddFactorsCard : ∃! f, IsMaximalAddFactorsCard f := by
  refine ⟨Aux.minSumPrimeCount, (isMaximalAddFactorsCard_iff _).2 rfl, ?_⟩
  exact fun f hf => (isMaximalAddFactorsCard_iff f).1 hf

/-- The elementary coloring bound, which is weaker than the conjectured limit. -/
theorem le_two_pow_of_isMaximalAddFactorsCard {f : ℕ → ℕ}
    (hf : IsMaximalAddFactorsCard f) (n : ℕ) : n ≤ 2 ^ f n + 1 := by
  rw [(isMaximalAddFactorsCard_iff f).1 hf]
  exact Aux.le_two_pow_minSumPrimeCount_add_one n

/-- The extremal function itself tends to infinity. This does not imply that
its ratio to the logarithm does so. -/
theorem tendsto_of_isMaximalAddFactorsCard {f : ℕ → ℕ}
    (hf : IsMaximalAddFactorsCard f) : Tendsto f atTop atTop := by
  rw [(isMaximalAddFactorsCard_iff f).1 hf]
  exact Aux.minSumPrimeCount_tendsto_atTop

/-- An exact uniform finite-set reformulation of the unresolved assertion. -/
theorem superlogarithmic_iff_uniform :
    (∀ f : ℕ → ℕ, IsMaximalAddFactorsCard f →
      Tendsto (fun n => (f n : ℝ) / Real.log n) atTop atTop) ↔
    ∀ C : ℝ, ∃ N : ℕ, ∀ A : Finset ℕ, N ≤ A.card →
      C * Real.log A.card ≤ Aux.sumPrimeCount A := by
  rw [← Aux.tendsto_minSumPrimeCount_div_log_iff]
  constructor
  · intro h
    exact h Aux.minSumPrimeCount ((isMaximalAddFactorsCard_iff _).2 rfl)
  · intro h f hf
    simpa only [(isMaximalAddFactorsCard_iff f).1 hf] using h

/--
Let $f(n)$ be maximal such that if $A\subseteq\mathbb{N}$ has $|A| = n$ then
$\prod_{a\neq b\in A}(a + b)$ has at least $f(n)$ distinct prime factors.
Is it true that $\frac{f(n)}{\log n} \to\infty$?
-/
theorem erdos_126 : ∀ (f : ℕ → ℕ), IsMaximalAddFactorsCard f →
    Tendsto (fun n => f n / Real.log n) atTop atTop := by
  sorry

end Erdos126

theorem Erdos126.erdos_126.disproof : ¬ (type_of% @Erdos126.erdos_126) := sorry
