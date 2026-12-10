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
  apply growth_of_bound
  intro n
  -- The greatest uniform lower bound is attained: otherwise it could be increased by one.
  let w (A : Finset ℕ) := (∏ ⟨a, b⟩ ∈ A.offDiag, (a + b)).primeFactors.card
  have hmin : ∃ A : Finset ℕ, A.card = n ∧ w A = f n := by
    by_contra! h
    have hnext (A : Finset ℕ) (hc : A.card = n) : f n + 1 ≤ w A := by
      have hlow : f n ≤ w A := (hf n).1 A hc
      have hne := h A hc
      omega
    exact Nat.not_succ_le_self _ ((hf n).2 hnext)
  obtain ⟨A, hA, hval⟩ := hmin
  have hbound := supported_card_bound (supported_by_product A)
    (fun _ hp => Nat.prime_of_mem_primeFactors hp)
  change A.card ≤ 1 + (2 + 2 * w A * (1 + (8 * w A * (w A + 1)) * w A)) at hbound
  simpa only [hA, hval] using hbound

end Erdos126

theorem Erdos126.erdos_126.disproof : ¬ (type_of% @Erdos126.erdos_126) := sorry
