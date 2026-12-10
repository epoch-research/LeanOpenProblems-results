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
  apply E126Aux.growth_of_cubic f
  intro n
  let g (A : Finset ℕ) := (∏ pair ∈ A.offDiag, (pair.1 + pair.2)).primeFactors.card
  have hw : ∃ A : Finset ℕ, A.card = n ∧ g A ≤ f n := by
    by_contra! hn
    have himp : ∀ A : Finset ℕ, A.card = n → f n + 1 ≤ g A := fun A hA => hn A hA
    have hle : f n + 1 ≤ f n := (hf n).2 himp
    omega
  obtain ⟨A,hA,hg⟩ := hw
  let prod := ∏ pair ∈ A.offDiag, (pair.1 + pair.2)
  let P := prod.primeFactors
  have hprod : prod ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro z hz
    have hne := (Finset.mem_offDiag.mp hz).2.2
    omega
  let B := A.erase 0
  have hsub : B ⊆ A := Finset.erase_subset _ _
  have hp (p : ℕ) (hp : p ∈ P) : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hpos (x : ℕ) (hx : x ∈ B) : 0 < x := Nat.pos_of_ne_zero (Finset.mem_erase.mp hx).1
  have hsup (a : ℕ) (ha : a∈B) (b : ℕ) (hb : b∈B) (hne : a≠b) : (a+b).primeFactors ⊆ P := by
    have hm : (a,b) ∈ A.offDiag := Finset.mem_offDiag.mpr ⟨hsub ha,hsub hb,hne⟩
    exact Nat.primeFactors_mono (Finset.dvd_prod_of_mem (fun (z : ℕ × ℕ) => z.1 + z.2) hm) hprod
  have hbound := E126Aux.card_bound hpos hp hsup
  change P.card ≤ f n at hg
  have hcard : A.card ≤ B.card + 1 := by
    by_cases h : 0 ∈ A
    · exact (Finset.card_erase_add_one h).symm.le
    · simp [B, Finset.erase_eq_of_notMem h]
  have hmono := Nat.pow_le_pow_left hg 3
  omega

end Erdos126

theorem Erdos126.erdos_126.disproof : ¬ (type_of% @Erdos126.erdos_126) := sorry
