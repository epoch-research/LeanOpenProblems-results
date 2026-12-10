import FormalConjecturesUtil
import Submission.CardinalBound
import Submission.CubicLimit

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
  apply Erdos126Aux.tendsto_of_cubic
  intro n
  let P (A : Finset ℕ) := ∏ z ∈ A.offDiag, (z.1 + z.2)
  -- A greatest universal lower bound in ℕ is attained: otherwise it can be increased.
  obtain ⟨A, hA, hmin⟩ : ∃ A : Finset ℕ, A.card = n ∧ (P A).primeFactors.card = f n := by
    by_contra! h
    have hbad : f n + 1 ≤ f n := (hf n).2 (by
      intro A hAn
      have h₁ : f n ≤ (P A).primeFactors.card := (hf n).1 A hAn
      have h₂ := h A hAn
      change f n + 1 ≤ (P A).primeFactors.card
      omega)
    omega
  have hprod : P A ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    rintro ⟨x,y⟩ hxy
    have hne : x ≠ y := (Finset.mem_offDiag.mp hxy).2.2
    dsimp only
    omega
  have hbound := Erdos126Aux.positive_bound (A := A.erase 0) (S := (P A).primeFactors)
    (fun _ hx => Nat.pos_of_ne_zero (Finset.mem_erase.mp hx).1)
    (fun _ hp => Nat.prime_of_mem_primeFactors hp) (by
      intro a ha b hb hab
      have hpair : (a,b) ∈ A.offDiag := Finset.mem_offDiag.mpr
        ⟨Finset.mem_of_mem_erase ha, Finset.mem_of_mem_erase hb, hab⟩
      have hsum : a + b ∣ P A := Finset.dvd_prod_of_mem (fun z : ℕ × ℕ => z.1 + z.2) hpair
      exact Nat.primeFactors_mono (Erdos126Aux.rs_dvd_sum.trans hsum) hprod)
  rw [hmin] at hbound
  by_cases hz : 0 ∈ A
  · have := Finset.card_erase_add_one hz
    omega
  · rw [Finset.erase_eq_of_notMem hz, hA] at hbound
    omega

end Erdos126

theorem Erdos126.erdos_126.disproof : ¬ (type_of% @Erdos126.erdos_126) := sorry
