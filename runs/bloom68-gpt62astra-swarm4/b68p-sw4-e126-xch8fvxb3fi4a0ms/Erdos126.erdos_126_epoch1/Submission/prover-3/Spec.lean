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
  intro f hf
  apply tendsto_div_log_of_cube f 290
  intro n
  by_contra! hbad
  have hh : f n + 1 ≤ f n := (hf n).2 (by
    intro A hA
    have hb := card_poly A
    rw [hA] at hb
    apply Nat.succ_le_of_lt
    apply lt_of_not_ge
    intro hle
    have hm := Nat.mul_le_mul_left 290 (Nat.pow_le_pow_left hle 3)
    exact (not_lt_of_ge (hb.trans (Nat.add_le_add_left hm 290))) hbad)
  omega

end Erdos126

theorem Erdos126.erdos_126.disproof : ¬ (type_of% @Erdos126.erdos_126) := sorry
