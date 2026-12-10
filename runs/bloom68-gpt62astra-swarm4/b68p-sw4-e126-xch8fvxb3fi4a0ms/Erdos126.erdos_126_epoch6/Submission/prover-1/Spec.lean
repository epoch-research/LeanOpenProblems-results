import FormalConjecturesUtil
import Submission.Bound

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

/-- Product of pairwise sums over ordered pairs of distinct elements. -/
def pairProduct (A : Finset ℕ) : ℕ :=
  ∏ ⟨a, b⟩ ∈ A.offDiag, (a + b)

/-- Removing zero costs at most one element in the positive-set cardinality bound. -/
theorem card_le_pairProduct_poly (A : Finset ℕ) :
    A.card ≤ 301 + 12 * (pairProduct A).primeFactors.card ^ 3 := by
  have hQ : pairProduct A ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    rintro ⟨x, y⟩ hxy
    have hne := (Finset.mem_offDiag.mp hxy).2.2
    change x + y ≠ 0
    omega
  have h := E126Core.card_poly (A.erase 0) (pairProduct A).primeFactors
    (fun _ hx ↦ (Finset.mem_erase.mp hx).1) (fun _ hp ↦ Nat.prime_of_mem_primeFactors hp)
    (by
      intro x hx y hy hne
      apply Nat.primeFactors_mono _ hQ
      exact Finset.dvd_prod_of_mem (a := (x, y)) (s := A.offDiag)
        (fun ij : ℕ × ℕ ↦ ij.1 + ij.2)
        (Finset.mem_offDiag.mpr ⟨(Finset.mem_erase.mp hx).2, (Finset.mem_erase.mp hy).2, hne⟩))
  have herase : A.card - 1 ≤ (A.erase 0).card := Finset.pred_card_le_card_erase
  omega

/-- If the maximal lower bound were never attained, its successor would also work. -/
theorem exists_attaining_pairProduct (f : ℕ → ℕ) (hf : IsMaximalAddFactorsCard f)
    (n : ℕ) : ∃ A : Finset ℕ, A.card = n ∧ (pairProduct A).primeFactors.card = f n := by
  by_contra h
  have hup : f n + 1 ≤ f n := (hf n).2 (by
    intro A hA
    have hlo : f n ≤ (pairProduct A).primeFactors.card := (hf n).1 A hA
    have hne : (pairProduct A).primeFactors.card ≠ f n := fun heq ↦ h ⟨A, hA, heq⟩
    change f n + 1 ≤ (pairProduct A).primeFactors.card
    omega)
  omega

/-- Polynomial cardinality bound at the attained minimum. -/
theorem card_le_maximal_poly (f : ℕ → ℕ) (hf : IsMaximalAddFactorsCard f) (n : ℕ) :
    n ≤ 301 + 12 * (f n) ^ 3 := by
  obtain ⟨A, hA, hQ⟩ := exists_attaining_pairProduct f hf n
  simpa only [hA, hQ] using card_le_pairProduct_poly A

private theorem cubeRoot_le_three_mul (f : ℕ → ℕ) (hf : IsMaximalAddFactorsCard f)
    (n : ℕ) (hn : 602 ≤ n) : (n : ℝ) ^ (3 : ℝ)⁻¹ ≤ 3 * (f n : ℝ) := by
  have h := card_le_maximal_poly f hf n
  have hcube : n ≤ (3 * f n) ^ 3 := calc
    n ≤ 27 * (f n) ^ 3 := by omega
    _ = (3 * f n) ^ 3 := by ring
  apply le_of_pow_le_pow_left₀ (n := 3) (by decide) (by positivity)
  calc
    _ = (n : ℝ) := Real.rpow_inv_natCast_pow (n := 3) (by positivity) (by decide)
    _ ≤ (3 * (f n : ℝ)) ^ 3 := by exact_mod_cast hcube

/--
Let $f(n)$ be maximal such that if $A\subseteq\mathbb{N}$ has $|A| = n$ then
$\prod_{a\neq b\in A}(a + b)$ has at least $f(n)$ distinct prime factors.
Is it true that $\frac{f(n)}{\log n} \to\infty$?
-/
theorem erdos_126 : ∀ (f : ℕ → ℕ), IsMaximalAddFactorsCard f →
    Tendsto (fun n => f n / Real.log n) atTop atTop := by
  intro f hf
  refine tendsto_atTop.2 fun b ↦ ?_
  obtain ⟨k, hk⟩ := exists_nat_ge b
  have hlog := Asymptotics.isLittleO_iff_nat_mul_le.1
    (isLittleO_log_rpow_atTop (show 0 < (3 : ℝ)⁻¹ by norm_num)) (3 * k)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hlog, eventually_ge_atTop (602 : ℕ)]
    with n hL hn
  have hpos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  change ↑(3 * k) * ‖Real.log (n : ℝ)‖ ≤ ‖(n : ℝ) ^ (3 : ℝ)⁻¹‖ at hL
  rw [Real.norm_of_nonneg hpos.le, Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _),
    Nat.cast_mul, Nat.cast_ofNat] at hL
  apply hk.trans
  apply (le_div_iff₀ hpos).2
  linarith only [hL, cubeRoot_le_three_mul f hf n hn]

end Erdos126

theorem Erdos126.erdos_126.disproof : ¬ (type_of% @Erdos126.erdos_126) := sorry
