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
  apply Erdos126Proof.cubic_growth_limit_eventually f
  filter_upwards [eventually_ge_atTop (3 : ℕ)] with n hn
  have hex : ∃ A : Finset ℕ, A.card = n ∧
      (∏ ⟨a,b⟩ ∈ A.offDiag, (a+b)).primeFactors.card ≤ f n := by
    by_contra h
    push Not at h
    have hh : f n + 1 ≤ f n := (hf n).2 (by
      intro A hA
      exact Nat.succ_le_of_lt (h A hA))
    omega
  obtain ⟨A,hA,hcost⟩ := hex
  have hh := Erdos126Proof.card_bound A
  rw [hA] at hh
  let m := (∏ ab ∈ A.offDiag, (ab.1 + ab.2)).primeFactors.card
  change n ≤ 2 + 8 * m ^ 3 at hh
  change m ≤ f n at hcost
  have hp : m ^ 3 ≤ (f n) ^ 3 := Nat.pow_le_pow_left hcost 3
  omega

end Erdos126

theorem Erdos126.erdos_126.disproof : ¬ (type_of% @Erdos126.erdos_126) := sorry
