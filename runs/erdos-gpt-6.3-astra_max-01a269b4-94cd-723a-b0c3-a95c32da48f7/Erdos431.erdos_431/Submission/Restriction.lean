import Submission.ThirdMoment
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The required third moment grows at most as a fixed power of the logarithm,
uniformly in the choice of a nonempty subsample and in the fineness of the grid. -/
namespace Erdos431
open Finset Filter Real
noncomputable section

theorem many_primes : ∀ᶠ P : ℕ in atTop,
    log 2 / 2 * P ≤ (#P.primesLE:ℝ) * log P := by
  have hl : 0 < log 2 := log_pos (by norm_num)
  have ho := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (isLittleO_log_id_atTop.def (by positivity : 0 < log 2 / 4))
  filter_upwards [ho,eventually_ge_atTop 2] with n hlog hn
  change ‖log (n:ℝ)‖ ≤ log 2 / 4 * ‖(n:ℝ)‖ at hlog
  have hn' : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  rw [Real.norm_of_nonneg (log_nonneg (by linarith)),Real.norm_of_nonneg (by positivity)] at hlog
  have h : log ((n:ℝ)+1) ≤ log n + log n := by
    rw [← log_mul (by positivity : (n:ℝ) ≠ 0) (by positivity)]
    exact log_le_log (by positivity) (by nlinarith)
  rw [Nat.primesLE_card_eq_primeCounting]
  have hh := (Chebyshev.psi_ge n).trans (Chebyshev.psi_le_primeCounting_mul_log n)
  linarith only [hh,h,hlog]

private theorem many_at_powers {m : ℕ} (hm : 0 < m) : ∀ᶠ r : ℕ in atTop,
    ((r^m:ℕ):ℝ)^3 ≤ (r:ℝ)*(#(r^m).primesLE:ℝ)^3 := by
  have hl : 0 < log 2 := log_pos (by norm_num)
  let c := (log 2 / 2) / m
  have hc : 0 < c := by unfold c; positivity
  have h := (isLittleO_log_rpow_rpow_atTop ((3:ℕ):ℝ) (show (0:ℝ) < 1 by norm_num)).def
    (pow_pos hc 3)
  obtain ⟨n,hn⟩ := eventually_atTop.mp many_primes
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually h,eventually_ge_atTop 1,
    eventually_ge_atTop n] with r hr hr' hnr
  change ‖log (r:ℝ)^((3:ℕ):ℝ)‖ ≤ c^3 * ‖(r:ℝ)^(1:ℝ)‖ at hr
  have hnl := log_nonneg (show 1 ≤ (r:ℝ) by exact_mod_cast hr')
  rw [rpow_natCast, rpow_one,Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity)] at hr
  have hp := hn (r^m) (hnr.trans (Nat.le_self_pow hm.ne' _))
  have h' : c * ((r^m:ℕ):ℝ) ≤ (#(r^m).primesLE:ℝ) * log r := by
    unfold c
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    rw [Nat.cast_pow,log_pow] at hp
    rw [Nat.cast_pow]; linarith only [hp]
  apply le_of_mul_le_mul_left _ (pow_pos hc 3)
  rw [← mul_pow]
  refine (pow_le_pow_left₀ (by positivity) h' _).trans ?_
  rw [mul_pow]; linarith only [mul_le_mul_of_nonneg_left hr
    (by positivity : (0:ℝ) ≤ (#(r^m).primesLE:ℝ)^3)]

def shortScale (X : ℕ) := ⌈(expense X)^2 + 1⌉₊

theorem shortScale_tendsto : Tendsto shortScale atTop atTop := by
  suffices hh : Tendsto (fun x ↦ (expense x)^2+1) atTop atTop from tendsto_nat_ceil_atTop.comp hh
  have ht := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hc : 0 < log 2 := log_pos (by norm_num)
  have hu : Tendsto expense atTop atTop :=
    tendsto_atTop_add_const_left _ _ ((ht.const_mul_atTop (show (0:ℝ) < 2 by norm_num)).atTop_div_const hc)
  exact tendsto_atTop_add_const_right _ _ ((tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp hu)

theorem shortScale_le : ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop,
    (shortScale X : ℝ) ≤ C * (log X)^2 := by
  have hl : 0 < log 2 := log_pos (by norm_num)
  refine ⟨(1 + 2/log 2)^2 + 2,by positivity,?_⟩
  filter_upwards [(tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually
    (eventually_ge_atTop 1)] with X hX
  change 1 ≤ log (X:ℝ) at hX
  have ht : expense X ≤ (1 + 2/log 2)*log X := by
    unfold expense; rw [mul_div_right_comm]; linarith only [hX]
  have he : 0 ≤ expense X := by unfold expense; have h := zero_le_one.trans hX; positivity
  have h := Nat.ceil_lt_add_one (by positivity : 0 ≤ (expense X)^2 + 1)
  unfold shortScale
  linarith only [h,pow_le_pow_left₀ he ht 2,one_le_pow₀ hX (n := 2)]

theorem Decomposition.restriction {A B : Set ℕ} {k : ℕ} (h : Decomposition A B k)
    (hA : A.Infinite) (hB : B.Infinite) :
    ∃ m : ℕ, 0 < m ∧ ∀ᶠ X : ℕ in atTop, ∀ N : ℕ, X < N →
      (∀ p ∈ ((shortScale X)^m).primesLE, p ∣ N) → ∀ W : Finset ℕ, W.Nonempty →
      (∀ w ∈ W, w ∈ A ∧ w ≤ X) →
      (∑ i ∈ range N, amp W N i ^ 3) ≤ 516 * (((shortScale X)^m:ℕ):ℝ)^2 * N := by
  suffices aux : ∀ m : ℕ, 1000000 ≤ m → ∀ᶠ X : ℕ in atTop, ∀ N : ℕ, X < N →
      (∀ p ∈ ((shortScale X)^((m+4)*2)).primesLE, p ∣ N) → ∀ W : Finset ℕ, W.Nonempty →
      (∀ w ∈ W, w ∈ A ∧ w ≤ X) →
      (∑ i ∈ range N, amp W N i ^ 3) ≤ 516 * (((shortScale X)^((m+4)*2):ℕ):ℝ)^2 * N by
    exact ⟨_,by decide,aux 1000000 le_rfl⟩
  intro m hm
  have hsize := (tendsto_natCast_atTop_atTop (R := ℝ)).comp shortScale_tendsto
  filter_upwards [shortScale_tendsto.eventually (h.samples hA hB hm),
    shortScale_tendsto.eventually (many_at_powers (by positivity : 0 < (m+4)*2)),
    hsize.eventually (eventually_ge_atTop (8*lsConstant^2)),
    shortScale_tendsto.eventually (eventually_ge_atTop 1),eventually_ge_atTop 1]
    with X hs hc ht hr hx
  obtain ⟨V,hv⟩ := hs
  intro N hn hd W hw hW
  exact hv.moment (pow_pos hr _) ht hc (fun w h ↦ (hW w h).1) hx hn (fun w h ↦ (hW w h).2)
    hw hd (Nat.le_ceil _)
end
end Erdos431
