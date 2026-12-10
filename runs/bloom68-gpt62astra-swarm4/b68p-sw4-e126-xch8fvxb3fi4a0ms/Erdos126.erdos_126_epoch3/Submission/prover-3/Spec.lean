import FormalConjecturesUtil
import Submission.MainBound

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

private theorem prime_count_bound (A : Finset ℕ) : A.card ≤ 1025 +
    10*((∏ t ∈ A.offDiag, (t.1+t.2)).primeFactors.card+1)^3 := by
  classical
  let N := ∏ t ∈ A.offDiag, (t.1+t.2)
  have hN : N ≠ 0 := by
    refine (Finset.prod_pos (fun z hz ↦ ?_) : 0 < ∏ t ∈ A.offDiag, (t.1+t.2)).ne'
    have hz' := (Finset.mem_offDiag.mp hz).2.2
    omega
  have h := E126.main_bound (A.erase 0) N.primeFactors
    (fun _ hy ↦ (Finset.mem_erase.mp hy).1)
    (fun _ hp ↦ Nat.prime_of_mem_primeFactors hp) (fun x hx y hy hxy ↦ ?_)
  have hc : A.card ≤ (A.erase 0).card+1 := by
    by_cases h0 : 0 ∈ A
    · rw [Finset.card_erase_of_mem h0]; omega
    · simp [Finset.erase_eq_of_notMem h0]
  change A.card ≤ 1025 + 10*(N.primeFactors.card+1)^3
  omega
  all_goals
    apply Nat.primeFactors_mono _ hN
    exact Finset.dvd_prod_of_mem (fun z ↦ z.1 + z.2) (Finset.mem_offDiag.mpr
      ⟨(Finset.mem_erase.mp hx).2,(Finset.mem_erase.mp hy).2,hxy⟩ : (x,y) ∈ A.offDiag)

private theorem count_lower {f : ℕ → ℕ} (hf : IsMaximalAddFactorsCard f) (n : ℕ) :
    n ≤ 1025 + 10*(f n+1)^3 := by
  by_contra! hn
  have hg := hf n
  have hh : f n+1 ≤ f n := hg.2 (by
    intro A hA
    change f n+1 ≤ (∏ t ∈ A.offDiag, (t.1+t.2)).primeFactors.card
    by_contra! h
    have hb := prime_count_bound A
    have hl : (∏ t ∈ A.offDiag, (t.1+t.2)).primeFactors.card ≤ f n := by omega
    rw [hA] at hb
    apply hn.not_ge (hb.trans ?_)
    gcongr)
  omega

/--
Let $f(n)$ be maximal such that if $A\subseteq\mathbb{N}$ has $|A| = n$ then
$\prod_{a\neq b\in A}(a + b)$ has at least $f(n)$ distinct prime factors.
Is it true that $\frac{f(n)}{\log n} \to\infty$?
-/
theorem erdos_126 : ∀ (f : ℕ → ℕ), IsMaximalAddFactorsCard f →
    Tendsto (fun n => f n / Real.log n) atTop atTop := by
  intro f hf
  refine tendsto_atTop.mpr fun M ↦ ?_
  let K : ℝ := |M|+1
  have hK : 0 < K := by dsimp [K]; positivity
  have hCK : 0 < (1105*K^3) := by positivity
  have hl : (fun x : ℝ ↦ Real.log x ^ (3:ℕ)) =o[atTop] (fun x ↦ x) := by
    simpa using isLittleO_log_rpow_rpow_atTop (3:ℝ) one_pos
  have hl' := tendsto_natCast_atTop_atTop.eventually (hl.bound (c:=(1105*K^3)⁻¹) (inv_pos.mpr hCK))
  filter_upwards [hl', eventually_ge_atTop (1036:ℕ)] with n hn hlarge
  have hlog : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hc := count_lower hf n
  have hfpos : 1 ≤ f n := by
    by_contra! h
    have hzero : f n = 0 := by omega
    norm_num [hzero] at hc
    omega
  have hfn : n ≤ 1105*(f n)^3 := by
    have hle := Nat.pow_le_pow_left (show f n + 1 ≤ 2*f n by omega) 3
    nlinarith [Nat.one_le_pow 3 (f n) hfpos]
  have hnon : (0:ℝ) ≤ (f n:ℝ) := by positivity
  have hn' : (n:ℝ) ≤ 1105*(f n:ℝ)^3 := by exact_mod_cast hfn
  simp only [Real.norm_eq_abs, abs_pow, abs_of_nonneg hlog.le, abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n)] at hn
  have hpow : (K * Real.log n)^3 ≤ (f n:ℝ)^3 := by
    change Real.log n ^ 3 ≤ (1105*K^3)⁻¹ * n at hn
    rw [← div_eq_inv_mul] at hn
    have h := (le_div_iff₀ hCK).mp hn
    nlinarith only [h,hn']
  apply (le_div_iff₀ hlog).mpr
  calc
    M * Real.log n ≤ K * Real.log n := by
      exact mul_le_mul_of_nonneg_right (by dsimp [K]; linarith [le_abs_self M]) hlog.le
    _ ≤ _ := (pow_le_pow_iff_left₀ (mul_nonneg hK.le hlog.le) hnon (by decide : (3:ℕ) ≠ 0)).mp hpow

end Erdos126

theorem Erdos126.erdos_126.disproof : ¬ (type_of% @Erdos126.erdos_126) := sorry
