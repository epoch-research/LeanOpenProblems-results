import FormalConjecturesUtil
import Submission.Cover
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
  apply E126.cubic_implies_limit
  intro n
  -- If every prime count exceeded `f n`, then `f n + 1` would also be
  -- a universal lower bound, contradicting maximality.
  have hex : ∃ A : Finset ℕ, A.card = n ∧ (E126.support A).card ≤ f n := by
    by_contra! h
    have hnext : ∀ A : Finset ℕ, A.card = n → f n + 1 ≤ (E126.support A).card := h
    have hle : f n + 1 ≤ f n := (hf n).2 hnext
    omega
  obtain ⟨A, ha, hA⟩ := hex
  calc
    n = A.card := ha.symm
    _ ≤ 20 * ((E126.support A).card + 1) ^ 3 := E126.card_le_cubic A
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right hA _) _)

end Erdos126

theorem Erdos126.erdos_126.disproof : ¬ (type_of% @Erdos126.erdos_126) := sorry
