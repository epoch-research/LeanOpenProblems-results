import FormalConjecturesUtil
import Submission.Counting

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

private abbrev sumProd (A : Finset ℕ) : ℕ := ∏ ⟨a, b⟩ ∈ A.offDiag, (a + b)

/-- The greatest universal lower bound is attained by some set. -/
private theorem realizes {f : ℕ → ℕ} (hf : IsMaximalAddFactorsCard f) (n : ℕ) :
    ∃ A : Finset ℕ, A.card = n ∧ (sumProd A).primeFactors.card = f n := by
  by_contra! h
  have hbad : f n + 1 ≤ f n := (hf n).2 (by
    intro A hA
    exact Nat.succ_le_of_lt <| Nat.lt_of_le_of_ne ((hf n).1 A hA) (Ne.symm <| h A hA))
  omega

private theorem size_bound {f : ℕ → ℕ} (hf : IsMaximalAddFactorsCard f) {n : ℕ} (hn : 258 ≤ n) :
    n ≤ 51 * (f n)^3 := by
  obtain ⟨A, hA, hs⟩ := realizes hf n
  let S := (sumProd A).primeFactors
  have hprod : 0 < sumProd A := by
    refine Finset.prod_pos ?_
    rintro ⟨x, y⟩ hxy
    have hne := (Finset.mem_offDiag.mp hxy).2.2
    dsimp
    omega
  let T := A.erase 0
  have hpos (x : ℕ) (hx : x ∈ T) : 0 < x := Nat.pos_of_ne_zero (Finset.mem_erase.mp hx).1
  have hcard : n ≤ T.card + 1 := by
    simp only [T, Finset.card_erase_eq_ite, hA]
    split <;> omega
  have hsm (x : ℕ) (hx : x ∈ T) (y : ℕ) (hy : y ∈ T) (hxy : x ≠ y) :
      (x + y).primeFactors ⊆ S := by
    apply Nat.primeFactors_mono _ hprod.ne'
    exact Finset.dvd_prod_of_mem (fun z : ℕ × ℕ => z.1 + z.2)
      (show (x, y) ∈ A.offDiag from Finset.mem_offDiag.mpr
        ⟨(Finset.mem_erase.mp hx).2, (Finset.mem_erase.mp hy).2, hxy⟩)
  have hb := card_le_of_smooth T S hpos (by omega) (fun _ hp => Nat.prime_of_mem_primeFactors hp) hsm
  change S.card = f n at hs
  rw [hs] at hb
  omega

/--
Let $f(n)$ be maximal such that if $A\subseteq\mathbb{N}$ has $|A| = n$ then
$\prod_{a\neq b\in A}(a + b)$ has at least $f(n)$ distinct prime factors.
Is it true that $\frac{f(n)}{\log n} \to\infty$?
-/
theorem erdos_126 : ∀ (f : ℕ → ℕ), IsMaximalAddFactorsCard f →
    Tendsto (fun n => f n / Real.log n) atTop atTop := by
  intro f hf
  apply tendsto_atTop.mpr
  intro r
  obtain ⟨m, hm⟩ := exists_nat_ge r
  have hsmall := (((Real.isLittleO_pow_log_id_atTop (n := 3)).const_mul_left (51 * (m : ℝ)^3)).comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))).bound zero_lt_one
  filter_upwards [eventually_ge_atTop 258, hsmall] with n hn hlog
  change ‖51 * (m : ℝ)^3 * Real.log n ^ 3‖ ≤ 1 * ‖(n : ℝ)‖ at hlog
  simp only [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n), one_mul] at hlog
  have h₁ := (le_abs_self _).trans hlog
  have h₂ : (n : ℝ) ≤ 51 * (f n : ℝ)^3 := by exact_mod_cast size_bound hf hn
  have hpos := Real.log_pos (show (1 : ℝ) < n by exact_mod_cast (show 1 < n by omega))
  apply hm.trans <| (le_div_iff₀ hpos).mpr ?_
  apply (pow_le_pow_iff_left₀ (mul_nonneg (Nat.cast_nonneg m) hpos.le) (Nat.cast_nonneg (f n))
    (by decide : 3 ≠ 0)).mp
  rw [mul_pow]
  linarith only [h₁, h₂]

end Erdos126

theorem Erdos126.erdos_126.disproof : ¬ (type_of% @Erdos126.erdos_126) := sorry
