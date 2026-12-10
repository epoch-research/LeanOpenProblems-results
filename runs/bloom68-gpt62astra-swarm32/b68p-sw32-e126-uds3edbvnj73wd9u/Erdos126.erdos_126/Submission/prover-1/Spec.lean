import FormalConjecturesUtil
import Submission.Collect1
import Submission.Energy1
import Submission.Limit1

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
  unfold IsMaximalAddFactorsCard at hf
  apply limit1 (f := f) (g := fun (A : Finset ℕ) => (∏ ⟨a, b⟩ ∈ A.offDiag, (a + b)).primeFactors.card)
    (C := 27) (d := 3) _ hf
  intro A
  let m := ∏ z ∈ A.offDiag, (z.1 + z.2)
  let S := m.primeFactors
  have hm : m ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro z hz
    have hne := (Finset.mem_offDiag.mp hz).2.2
    omega
  have hp : ∀ p ∈ S, p.Prime := fun _ hp => Nat.prime_of_mem_primeFactors hp
  have hpos : ∀ x ∈ A.erase 0, 0 < x := fun _ hx => Nat.pos_of_ne_zero (Finset.mem_erase.mp hx).1
  have hs : ∀ x ∈ A.erase 0, ∀ y ∈ A.erase 0, x ≠ y → (x+y).primeFactors ⊆ S := by
    intro x hx y hy hxy
    apply Nat.primeFactors_mono _ hm
    exact Finset.dvd_prod_of_mem (fun z : ℕ × ℕ => z.1 + z.2)
      (Finset.mem_offDiag.mpr ⟨Finset.mem_of_mem_erase hx, Finset.mem_of_mem_erase hy, hxy⟩ : (x,y) ∈ A.offDiag)
  have h := cubic_of_energy1 energy1 hpos hp hs
  have he : A.card ≤ (A.erase 0).card + 1 := by
    by_cases h0 : 0 ∈ A
    · exact (Finset.card_erase_add_one h0).ge
    · simp [Finset.erase_eq_of_notMem h0]
  have h1 : 1 ≤ (S.card + 1)^3 := Nat.succ_le_of_lt (by positivity)
  have hA : A.card ≤ 27 * (S.card + 1)^3 := by omega
  change (A.card:ℝ) ≤ 27 * ((S.card:ℝ) + 1)^3
  exact_mod_cast hA

end Erdos126

theorem Erdos126.erdos_126.disproof : ¬ (type_of% @Erdos126.erdos_126) := sorry
