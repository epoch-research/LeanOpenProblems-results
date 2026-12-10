import FormalConjecturesUtil
import Submission.PairSums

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
  apply PairSums.polynomial_implies_uniform
  intro n
  -- If every support were strictly larger, `f n + 1` would also be a universal lower bound.
  have hex : ∃ A : Finset ℕ, A.card = n ∧ (PairSums.supp A).card ≤ f n := by
    by_contra! h
    have hm : f n + 1 ∈ {m | ∀ A : Finset ℕ, A.card = n → m ≤ (PairSums.supp A).card} := h
    have hle : f n + 1 ≤ f n := (hf n).2 hm
    omega
  obtain ⟨A, hn, hA⟩ := hex
  calc
    n = A.card := hn.symm
    _ ≤ 18 * ((PairSums.supp A).card + 1)^5 := PairSums.card_bound A
    _ ≤ _ := by gcongr

end Erdos126

theorem Erdos126.erdos_126.disproof : ¬ (type_of% @Erdos126.erdos_126) := sorry
