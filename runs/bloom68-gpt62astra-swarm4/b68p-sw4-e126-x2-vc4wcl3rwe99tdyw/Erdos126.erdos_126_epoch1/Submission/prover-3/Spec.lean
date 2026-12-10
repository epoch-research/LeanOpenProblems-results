import FormalConjecturesUtil
import Submission.Bound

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
  apply E126.limit_of_poly
  intro n
  obtain ⟨A,hcard,hcount⟩ : ∃ A : Finset ℕ, A.card=n ∧
      (∏ ⟨a,b⟩ ∈ A.offDiag, (a+b)).primeFactors.card ≤ f n := by
    by_contra! h
    exact Nat.not_succ_le_self (f n) ((hf n).2 (by intro A hA; exact h A hA))
  have hb := E126.all_card_bound E126.card_bound A
  rw [hcard] at hb
  exact hb.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right hcount 1) 5))

end Erdos126

theorem Erdos126.erdos_126.disproof : ¬ (type_of% @Erdos126.erdos_126) := sorry
