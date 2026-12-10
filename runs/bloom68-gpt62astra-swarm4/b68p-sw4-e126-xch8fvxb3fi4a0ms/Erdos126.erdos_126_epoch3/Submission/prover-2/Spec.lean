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

private def sumProd (A : Finset ℕ) : ℕ := ∏ z ∈ A.offDiag, (z.1 + z.2)

private theorem sumProd_bound (A : Finset ℕ) :
    A.card ≤ 1025 + 10 * ((sumProd A).primeFactors.card + 1)^3 := by
  have hP : sumProd A ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro z hz
    have := (Finset.mem_offDiag.mp hz).2.2
    omega
  have hh := E126.main_bound (A.erase 0) (sumProd A).primeFactors
    (fun x hx => (Finset.mem_erase.mp hx).1)
    (fun _ hp => Nat.prime_of_mem_primeFactors hp) (by
      intro x hx y hy hne
      apply Nat.primeFactors_mono _ hP
      exact Finset.dvd_prod_of_mem (fun z : ℕ × ℕ => z.1+z.2)
        (Finset.mem_offDiag.mpr ⟨Finset.mem_of_mem_erase hx, Finset.mem_of_mem_erase hy, hne⟩ :
          (x,y) ∈ A.offDiag))
  have := Finset.pred_card_le_card_erase (a:=0) (s:=A)
  omega

private theorem least_count_bound {f : ℕ → ℕ} (hf : IsMaximalAddFactorsCard f) (n : ℕ) :
    n ≤ 1025 + 10 * (f n + 1)^3 := by
  by_contra! hh
  have h' : f n + 1 ≤ f n := (hf n).2 (by
    intro A hA
    change f n + 1 ≤ (sumProd A).primeFactors.card
    by_contra! hb
    have hn := sumProd_bound A
    have hl : (sumProd A).primeFactors.card ≤ f n := by omega
    have : 1025 + 10 * ((sumProd A).primeFactors.card + 1)^3 ≤
        1025 + 10 * (f n + 1)^3 := by gcongr
    omega)
  omega

private theorem quartic_bound {n m : ℕ} (h : n ≤ 1025+10*(m+1)^3) (hn : 11000000 ≤ n) :
    n ≤ m^4 := by
  have hm : 100 ≤ m := by
    by_contra! hh
    have hle : m+1 ≤ 100 := by omega
    have : 1025+10*(m+1)^3 ≤ 1025+10*(100:ℕ)^3 := by gcongr
    omega
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hm
  apply h.trans
  rw [hk]
  ring_nf
  omega

/--
Let $f(n)$ be maximal such that if $A\subseteq\mathbb{N}$ has $|A| = n$ then
$\prod_{a\neq b\in A}(a + b)$ has at least $f(n)$ distinct prime factors.
Is it true that $\frac{f(n)}{\log n} \to\infty$?
-/
theorem erdos_126 : ∀ (f : ℕ → ℕ), IsMaximalAddFactorsCard f →
    Tendsto (fun n => f n / Real.log n) atTop atTop := by
  intro f hf
  have hr : ∀ᶠ n : ℕ in atTop, (n:ℝ) ^ ((4:ℝ)⁻¹) ≤ f n := by
    filter_upwards [eventually_ge_atTop (11000000:ℕ)] with n hn
    have hpow : (n:ℝ) ≤ (f n:ℝ)^4 := by
      exact_mod_cast quartic_bound (least_count_bound hf n) hn
    have hr := Real.rpow_le_rpow (Nat.cast_nonneg n) hpow (by norm_num : 0 ≤ (4:ℝ)⁻¹)
    exact hr.trans_eq (Real.pow_rpow_inv_natCast (Nat.cast_nonneg (f n)) (by decide : (4:ℕ) ≠ 0))
  refine tendsto_atTop.2 (fun C => ?_)
  let M : ℝ := max C 1
  have hCM : C ≤ M := le_max_left _ _
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hlog := ((isLittleO_log_rpow_atTop (show (0:ℝ) < (4:ℝ)⁻¹ by norm_num)).comp_tendsto
    (tendsto_natCast_atTop_atTop : Tendsto (Nat.cast : ℕ → ℝ) atTop atTop)).bound (inv_pos.mpr hM)
  filter_upwards [hr, hlog, eventually_ge_atTop (2:ℕ)] with n hn hl h2
  have hlogn : 0 < Real.log (n:ℝ) := Real.log_pos (by exact_mod_cast show 1<n by omega)
  simp only [Function.comp_apply, Real.norm_eq_abs, abs_of_nonneg hlogn.le,
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)] at hl
  apply hCM.trans
  apply (le_div_iff₀ hlogn).mpr
  exact (by calc
    M * Real.log (n:ℝ) ≤ M * (M⁻¹ * (n:ℝ)^((4:ℝ)⁻¹)) := by gcongr
    _ = (n:ℝ)^((4:ℝ)⁻¹) := by rw [← mul_assoc, mul_inv_cancel₀ hM.ne', one_mul]
    _ ≤ _ := hn)

end Erdos126

theorem Erdos126.erdos_126.disproof : ¬ (type_of% @Erdos126.erdos_126) := sorry
