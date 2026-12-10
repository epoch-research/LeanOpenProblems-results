import FormalConjecturesUtil
import Submission.Growth
import Submission.Far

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
  have hposBound (A S : Finset ℕ) (hpos : ∀ a ∈ A, 0 < a) (hS : ∀ p ∈ S, p.Prime)
      (hsub : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → (a+b).primeFactors ⊆ S) :
      A.card ≤ 2 * (S.card * (1 + 6 * S.card^2)) + 2 :=
    card_le_two_far_bounds A _ hpos fun T x hx hcap hT =>
      far_bound A S T x hx hpos hS hsub hcap hT
  apply cubic_growth
  intro n
  have hbad : ¬(∀ (A : Finset ℕ), A.card = n →
      f n + 1 ≤ (∏ z ∈ A.offDiag, (z.1 + z.2)).primeFactors.card) :=
    fun h => Nat.not_succ_le_self _ ((hf n).2 h)
  push Not at hbad
  obtain ⟨A, hcard, hsmall⟩ := hbad
  have hs : (∏ z ∈ A.offDiag, (z.1 + z.2)).primeFactors.card ≤ f n := by omega
  calc
    n = A.card := hcard.symm
    _ ≤ (3 * ((∏ z ∈ A.offDiag, (z.1 + z.2)).primeFactors.card + 1))^3 :=
      cubic_card_of_pos_bound hposBound A
    _ ≤ _ := by gcongr

end Erdos126

theorem Erdos126.erdos_126.disproof : ¬ (type_of% @Erdos126.erdos_126) := sorry
