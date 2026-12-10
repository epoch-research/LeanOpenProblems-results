import FormalConjecturesUtil
import Submission.PrimeBound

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
  apply PrimeBound.tendsto_of_cubic f
  intro n hn
  -- Otherwise `f n + 1` would be a strictly better uniform lower bound.
  have attained : ∃ A : Finset ℕ, A.card = n ∧ (PrimeBound.S A).card ≤ f n := by
    by_contra! h
    have hle : f n + 1 ≤ f n := (hf n).2 (fun A hA => Nat.succ_le_of_lt (h A hA))
    omega
  obtain ⟨A, rfl, hA⟩ := attained
  exact (PrimeBound.card_le_ten_cubes A hn).trans
    (Nat.mul_le_mul_left 10 (Nat.pow_le_pow_left hA 3))

end Erdos126

theorem Erdos126.erdos_126.disproof : ¬ (type_of% @Erdos126.erdos_126) := sorry
