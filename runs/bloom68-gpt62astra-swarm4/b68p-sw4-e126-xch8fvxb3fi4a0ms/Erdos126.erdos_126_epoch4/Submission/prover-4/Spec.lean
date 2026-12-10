import FormalConjecturesUtil
import Submission.Normalize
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
  apply asymptotic_of_bound f
  intro n
  by_contra! h
  have hlarge : f n+1 ≤ f n := by
    apply (hf n).2
    intro A hA
    have hbad := card_bound A
    rw [hA] at hbad
    by_contra hp
    have hle := Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.le_of_lt_succ (lt_of_not_ge hp)) 1) 4
    exact h.not_ge (hbad.trans (Nat.add_le_add_left (Nat.mul_le_mul_left 100 hle) 1))
  omega

end Erdos126

theorem Erdos126.erdos_126.disproof : ¬ (type_of% @Erdos126.erdos_126) := sorry
