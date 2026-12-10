import FormalConjecturesUtil
import Submission.Result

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
  apply tendsto_div_log_of_polybound f (C := 34) (d := 2) (by norm_num)
  filter_upwards with n
  obtain ⟨A, hA, hP⟩ := exists_stat_witness (G := fun A => (primeSet A).card) (hf n)
  have hn := card_le_sq_primeSet A
  rw [hA, hP] at hn
  have hreal : (n:ℝ) ≤ 2 + 32 * (f n : ℝ)^2 := by exact_mod_cast hn
  nlinarith [Nat.cast_nonneg (f n) (α := ℝ), sq_nonneg (f n : ℝ)]

end Erdos126

theorem Erdos126.erdos_126.disproof : ¬ (type_of% @Erdos126.erdos_126) := sorry
