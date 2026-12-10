import FormalConjecturesUtil
import Submission.Assembly
import Submission.Asymptotic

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
  classical
  intro f hf
  apply Erdos126Proof.tendsto_div_log_of_polynomial_bound f
  intro n
  let W : Finset ℕ → ℕ := fun A => (Erdos126Proof.sumProduct A).primeFactors.card
  have hex : ∃ k : ℕ, ∃ A : Finset ℕ, A.card = n ∧ W A = k :=
    ⟨W (Finset.range n), Finset.range n, Finset.card_range n, rfl⟩
  let k := Nat.find hex
  obtain ⟨A, hAn, hAk⟩ := Nat.find_spec hex
  change W A = k at hAk
  have hmin : ∀ B : Finset ℕ, B.card = n → k ≤ W B := by
    intro B hB
    exact Nat.find_min' hex ⟨B, hB, rfl⟩
  have hk_le : k ≤ f n := (hf n).2 hmin
  have hf_le : f n ≤ k := by
    have h := (hf n).1 A hAn
    change f n ≤ W A at h
    rwa [hAk] at h
  have hk : k = f n := Nat.le_antisymm hk_le hf_le
  have hbound := Erdos126Proof.card_le_primeFactors_sumProduct A
  change A.card ≤ 289 * (W A) ^ 5 + 2 at hbound
  simpa only [hAn, hAk, hk] using hbound

end Erdos126

theorem Erdos126.erdos_126.disproof : ¬ (type_of% @Erdos126.erdos_126) := sorry
