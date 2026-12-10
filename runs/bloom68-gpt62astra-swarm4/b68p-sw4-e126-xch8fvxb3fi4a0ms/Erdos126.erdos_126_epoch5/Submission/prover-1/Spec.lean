import FormalConjecturesUtil
import Submission.Anchor
import Submission.Height
import Submission.Combine
import Submission.Reduction
import Submission.Energy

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

private theorem normalized_card_le (A S : Finset ℕ)
    (hpos : ∀ a ∈ A, 0 < a) (hg : A.gcd id = 1) (hS : ∀ p ∈ S, Nat.Prime p)
    (hsm : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → (a+b).primeFactors ⊆ S) :
    A.card ≤ 1024 * (S.card+1)^5 := by
  classical
  by_cases hc : 1 < A.card
  · have hA : A.Nonempty := Finset.card_pos.mp (by omega)
    let H := A.max' hA
    have hm : H ∈ A := A.max'_mem hA
    have hle : ∀ x ∈ A, x ≤ H := fun x hx => A.le_max' x hx
    have hH : 1 < H := by
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hc
      have := hle a ha
      have := hle b hb
      have := hpos a ha
      have := hpos b hb
      omega
    exact combine_height_estimates A S H (by omega) hH
      (Erdos126.energy_bound A S H hpos hle hS hsm)
      (fun a ha => few_near_of_anchor A S H a hpos hsm hg hm ha
        (fun T L hs hr hL b hb => anchor_le A S T L hpos hs hr hL hsm b hb))
  · exact (by omega : A.card ≤ 1).trans (Nat.one_le_iff_ne_zero.mpr (by positivity))

/--
Let $f(n)$ be maximal such that if $A\subseteq\mathbb{N}$ has $|A| = n$ then
$\prod_{a\neq b\in A}(a + b)$ has at least $f(n)$ distinct prime factors.
Is it true that $\frac{f(n)}{\log n} \to\infty$?
-/
theorem erdos_126 : ∀ (f : ℕ → ℕ), IsMaximalAddFactorsCard f →
    Tendsto (fun n => f n / Real.log n) atTop atTop := by
  classical
  intro f hf
  apply tends_to_top_of_polynomial_bound 1025 5
  intro n
  obtain ⟨A, hcard, hmin⟩ : ∃ A : Finset ℕ, A.card = n ∧
      (∏ z ∈ A.offDiag, (z.1 + z.2)).primeFactors.card ≤ f n := by
    by_contra! hnone
    have h : f n + 1 ≤ f n := (hf n).2 (by
      change ∀ (A : Finset ℕ), A.card = n → _
      intro B hcard
      exact hnone B hcard)
    omega
  have h := lift_polynomial_bound (K:=1024) (D:=5) (by decide) normalized_card_le A
  calc
    n = A.card := hcard.symm
    A.card ≤ _ := h
    _ ≤ _ := by gcongr

end Erdos126

theorem Erdos126.erdos_126.disproof : ¬ (type_of% @Erdos126.erdos_126) := sorry
