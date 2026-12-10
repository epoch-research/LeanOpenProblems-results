import FormalConjecturesUtil
import Submission.EPoly
import Submission.EFin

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
  apply E126.limit_of_cubic
  intro n
  by_contra! hbad
  have hs : f n + 1 ≤ f n := (hf n).2 (show _ from by
    intro A hA
    change f n + 1 ≤ (E126.supp A).card
    by_contra! hl
    have hle : (E126.supp A).card ≤ f n := by omega
    have hbound := calc
      n = A.card := hA.symm
      _ ≤ 300 * ((E126.supp A).card + 1)^3 := E126.poly_all A
      _ ≤ 300 * (f n + 1)^3 := by gcongr
    omega)
  omega

end Erdos126

theorem Erdos126.erdos_126.disproof : ¬ (type_of% @Erdos126.erdos_126) := sorry
