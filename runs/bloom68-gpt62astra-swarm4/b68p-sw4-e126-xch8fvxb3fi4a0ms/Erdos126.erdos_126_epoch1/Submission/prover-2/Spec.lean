import FormalConjecturesUtil
import Submission.Reduction
import Submission.Offdiag
import Submission.Finish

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

theorem erdos126_of_prime_bound (C : ℕ)
    (hall : ∀ A : Finset ℕ, A.card ≤ C+C*(∏ ⟨a,b⟩ ∈ A.offDiag, (a+b)).primeFactors.card^3) :
    ∀ (f : ℕ → ℕ), IsMaximalAddFactorsCard f →
    Tendsto (fun n => f n / Real.log n) atTop atTop := by
  intro f hf
  apply tendsto_div_log_of_cube f C
  intro n
  by_contra! hbad
  have hh : f n + 1 ≤ f n := (hf n).2 (by
    intro A hA
    have hb := hall A
    rw [hA] at hb
    apply Nat.succ_le_of_lt
    apply lt_of_not_ge
    intro hle
    have hm := Nat.mul_le_mul_left C (Nat.pow_le_pow_left hle 3)
    omega)
  omega

/--
Let $f(n)$ be maximal such that if $A\subseteq\mathbb{N}$ has $|A| = n$ then
$\prod_{a\neq b\in A}(a + b)$ has at least $f(n)$ distinct prime factors.
Is it true that $\frac{f(n)}{\log n} \to\infty$?
-/
theorem erdos_126 : ∀ (f : ℕ → ℕ), IsMaximalAddFactorsCard f →
    Tendsto (fun n => f n / Real.log n) atTop atTop := by
  apply erdos126_of_prime_bound 290
  apply bound_all_of_pos 289
  intro A S hpos hpr hs
  apply positive_card_bound A S hpos hpr hs
  intro D a ha b hb hne hh
  exact anchored_kernel_neg hpr (hpos a ha) (hpos b hb) hne (hs a ha b hb hne) hh

end Erdos126

theorem Erdos126.erdos_126.disproof : ¬ (type_of% @Erdos126.erdos_126) := sorry
