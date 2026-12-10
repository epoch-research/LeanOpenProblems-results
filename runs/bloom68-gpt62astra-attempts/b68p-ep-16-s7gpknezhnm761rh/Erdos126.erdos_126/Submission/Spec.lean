import FormalConjecturesUtil
import Submission.Bound126
import Submission.Limit126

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
  apply limit_of_cubic_bound
  intro n
  let v (A : Finset ℕ) := (∏ ⟨a, b⟩ ∈ A.offDiag, (a + b)).primeFactors.card
  have hw : ∃ A : Finset ℕ, A.card = n ∧ v A ≤ f n := by
    by_contra! h
    have hl : f n + 1 ≤ f n := (hf n).2 (show ∀ A : Finset ℕ, A.card = n → f n + 1 ≤ v A from h)
    omega
  obtain ⟨A, hA, hv⟩ := hw
  calc
    n = A.card := hA.symm
    _ ≤ 66 * (v A + 1)^3 := product_card_bound A
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right hv 1) 3)

end Erdos126

theorem Erdos126.erdos_126.disproof : ¬ (type_of% @Erdos126.erdos_126) := sorry
