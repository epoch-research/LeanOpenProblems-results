import FormalConjecturesUtil
import Submission.Clique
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
  intro f hf
  apply tendsto_of_cubic_bound
  intro n
  by_contra h
  -- If `f n` were too small, `f n + 1` would still be a uniform lower bound.
  have hle : f n + 1 ≤ f n := (hf n).2 (by
    intro A hA
    by_contra! hlt
    have hu := cubic_for_set A
    rw [hA] at hu
    apply h
    exact hu.trans (by gcongr; exact Nat.lt_succ_iff.mp hlt))
  omega

end Erdos126

theorem Erdos126.erdos_126.disproof : ¬ (type_of% @Erdos126.erdos_126) := sorry
