import FormalConjecturesUtil
import Submission.Bounds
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
  apply Erdos126Aux.tendsto_div_log_of_cubic
  intro n
  have hex : ∃ A : Finset ℕ, A.card = n ∧
      (∏ z ∈ A.offDiag, (z.1 + z.2)).primeFactors.card ≤ f n := by
    by_contra h
    have hmem (A : Finset ℕ) (hA : A.card = n) :
        f n + 1 ≤ (∏ z ∈ A.offDiag, (z.1 + z.2)).primeFactors.card :=
      Nat.lt_of_not_ge (fun hle => h ⟨A, hA, hle⟩)
    have hbad : f n + 1 ≤ f n := (hf n).2 hmem
    omega
  obtain ⟨A, hA, hcard⟩ := hex
  calc n = A.card := hA.symm
       _ ≤ _ := (Erdos126Aux.sum_card_cubic A).trans
         (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left (Nat.add_le_add_right hcard 1) 3))

end Erdos126

theorem Erdos126.erdos_126.disproof : ¬ (type_of% @Erdos126.erdos_126) := sorry
