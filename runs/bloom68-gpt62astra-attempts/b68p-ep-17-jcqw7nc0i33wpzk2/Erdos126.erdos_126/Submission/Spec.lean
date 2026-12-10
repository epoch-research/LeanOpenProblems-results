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
  apply Smooth.tendsto_of_cubic
  filter_upwards [eventually_ge_atTop 3] with n hn
  let values : Set ℕ := {v | ∃ A : Finset ℕ, A.card = n ∧ (Smooth.pairProduct A).primeFactors.card = v}
  have hne : values.Nonempty := ⟨_, Finset.range n, Finset.card_range n, rfl⟩
  have hmin := isLeast_csInf hne
  obtain ⟨A, hA, hv⟩ := hmin.1
  have hle : sInf values ≤ f n := (hf n).2 (by
    intro B hB
    exact hmin.2 ⟨B, hB, rfl⟩)
  have hbound := Smooth.pairProduct_bound A (hA ▸ hn)
  rw [hA, hv] at hbound
  exact hbound.trans (by gcongr)

end Erdos126

theorem Erdos126.erdos_126.disproof : ¬ (type_of% @Erdos126.erdos_126) := sorry
