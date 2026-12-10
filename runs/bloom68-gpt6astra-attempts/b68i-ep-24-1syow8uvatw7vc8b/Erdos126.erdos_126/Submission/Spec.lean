import FormalConjecturesUtil
import Submission.ExtremalBound
import Submission.Limit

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
  apply E126Limit.completeLean f
  intro n
  let V : Set ℕ := {k | ∃ A : Finset ℕ, A.card = n ∧
    (∏ ⟨a, b⟩ ∈ A.offDiag, (a + b)).primeFactors.card = k}
  have hV : V.Nonempty := by
    exact ⟨_, Finset.range n, Finset.card_range n, rfl⟩
  have hmin : IsLeast V (sInf V) := isLeast_csInf hV
  obtain ⟨A, hA, hcount⟩ := hmin.1
  have hfm : f n ≤ sInf V := by
    simpa only [hcount] using (hf n).1 A hA
  have hmf : sInf V ≤ f n := by
    apply (hf n).2
    intro B hB
    exact hmin.2 ⟨B, hB, rfl⟩
  have heq : sInf V = f n := Nat.le_antisymm hmf hfm
  have hbound := E126Bound.card_le_eight_pow_four_add_two A
  simpa only [hA, hcount, heq] using hbound

end Erdos126

theorem Erdos126.erdos_126.disproof : ¬ (type_of% @Erdos126.erdos_126) := sorry
