import FormalConjecturesUtil
import Submission.CardBound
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
  classical
  intro f hf
  apply Erdos126Aux.limit_of_cubic_bound
  intro n
  let P (A : Finset ℕ) := ∏ ⟨a, b⟩ ∈ A.offDiag, (a + b)
  -- If the minimum were not attained, `f n + 1` would still be a universal bound.
  obtain ⟨A, hA, hmin⟩ : ∃ A : Finset ℕ, A.card = n ∧ (P A).primeFactors.card ≤ f n := by
    by_contra! h
    have hle : f n + 1 ≤ f n := by
      apply (hf n).2
      intro A hA
      exact h A hA
    omega
  let S := (P A).primeFactors
  have hP : P A ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    rintro ⟨x, y⟩ hxy
    have hn := (Finset.mem_offDiag.mp hxy).2.2
    change x + y ≠ 0
    omega
  have hpos : ∀ x ∈ A.erase 0, 0 < x := fun x hx => Nat.pos_of_ne_zero (Finset.mem_erase.mp hx).1
  have hs (x : ℕ) (hx : x ∈ A.erase 0) (y : ℕ) (hy : y ∈ A.erase 0) (hn : x ≠ y) :
      (x + y).primeFactors ⊆ S := by
    apply Nat.primeFactors_mono _ hP
    have hxy : (x, y) ∈ A.offDiag :=
      Finset.mem_offDiag.mpr ⟨Finset.mem_of_mem_erase hx, Finset.mem_of_mem_erase hy, hn⟩
    exact Finset.dvd_prod_of_mem (fun ⟨a, b⟩ => a + b) hxy
  have hcard := Erdos126Aux.positive_card_bound hpos (fun _ hp => Nat.prime_of_mem_primeFactors hp) hs
  calc
    n = A.card := hA.symm
    _ ≤ (A.erase 0).card + 1 := by
      by_cases h : 0 ∈ A
      · exact (Finset.card_erase_add_one h).ge
      · simp [Finset.erase_eq_of_notMem h]
    _ ≤ 256 * (S.card + 1)^3 + 1 := Nat.add_le_add_right hcard 1
    _ ≤ 257 * (S.card + 1)^3 := by
      have : 0 < (S.card + 1)^3 := by positivity
      omega
    _ ≤ 257 * (f n + 1)^3 := by gcongr

end Erdos126

theorem Erdos126.erdos_126.disproof : ¬ (type_of% @Erdos126.erdos_126) := sorry
