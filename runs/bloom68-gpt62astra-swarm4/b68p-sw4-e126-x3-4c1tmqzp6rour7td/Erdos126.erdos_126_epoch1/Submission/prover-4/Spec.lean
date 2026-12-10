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
  apply tendsto_div_log_of_polybound f (d := 2) (C := 33) (by norm_num)
  filter_upwards [eventually_ge_atTop (3 : ℕ)] with n hn
  obtain ⟨A, hA, he⟩ := exists_stat_witness (G := fun A => (rawProd A).primeFactors.card) (hf n)
  have hc := card_bound A (by omega)
  rw [hA, he] at hc
  have hc' : (n:ℝ) ≤ 32 * (f n : ℝ)^2 + 1 := by exact_mod_cast hc
  nlinarith [Nat.cast_nonneg (f n) (α := ℝ), sq_nonneg (f n : ℝ)]

end Erdos126

theorem Erdos126.erdos_126.disproof : ¬ (type_of% @Erdos126.erdos_126) := sorry
