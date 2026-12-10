import FormalConjecturesUtil
import Submission.FiniteBound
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
  intro f hf
  apply tendsto_of_cubic_bound
  intro n hn
  let pairProduct (A : Finset ℕ) : ℕ := ∏ ⟨a, b⟩ ∈ A.offDiag, (a + b)
  -- The greatest uniform lower bound is realized: otherwise it could be increased by one.
  have hreal : ∃ A : Finset ℕ, A.card = n ∧ (pairProduct A).primeFactors.card = f n := by
    by_contra! h
    have hup : f n + 1 ≤ f n := (hf n).2 (by
      intro A hA
      change f n + 1 ≤ (pairProduct A).primeFactors.card
      have hlo : f n ≤ (pairProduct A).primeFactors.card := (hf n).1 A hA
      have hne := h A hA
      omega)
    omega
  obtain ⟨A, hAn, hcard⟩ := hreal
  let X := A.erase 0
  let S := (pairProduct A).primeFactors
  have hX : ∀ x ∈ X, 0 < x := fun x hx => Nat.pos_of_ne_zero (Finset.mem_erase.mp hx).1
  have hsub : X ⊆ A := Finset.erase_subset _ _
  have hsize : n - 1 ≤ X.card := by
    simpa only [hAn, X] using (Finset.pred_card_le_card_erase (s := A) (a := 0))
  have hprod : pairProduct A ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    rintro ⟨a, b⟩ hab
    have hne : a ≠ b := (Finset.mem_offDiag.mp hab).2.2
    change a + b ≠ 0
    omega
  have hs : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → (x + y).primeFactors ⊆ S := by
    intro x hx y hy hxy p hp
    have hdiv : x + y ∣ pairProduct A := Finset.dvd_prod_of_mem (a := (x, y))
      (s := A.offDiag) (fun z : ℕ × ℕ => z.1 + z.2) (Finset.mem_offDiag.mpr ⟨hsub hx, hsub hy, hxy⟩)
    exact (Nat.prime_of_mem_primeFactors hp).mem_primeFactors
      ((Nat.dvd_of_mem_primeFactors hp).trans hdiv) hprod
  have hbound := positive_card_bound X S hX (fun _ hp => Nat.prime_of_mem_primeFactors hp)
    hs (by omega)
  change S.card = f n at hcard
  rw [hcard] at hbound
  omega

end Erdos126

theorem Erdos126.erdos_126.disproof : ¬ (type_of% @Erdos126.erdos_126) := sorry
