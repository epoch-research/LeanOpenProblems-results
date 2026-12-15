import Submission.Base
import Submission.AuxDef
import Submission.CovPair
import Submission.Mass

/-!
# Summing the covariance bound

For `d` a common divisor of `m,n`, give the pair weight
`(1/d) * (d/m) * (d/n)`. The term with `d = gcd m n` already suffices to
majorize `|cov x m n| / x`. Summing over all common divisors instead costs
only three harmonic sums: one for `d` and one for each cofactor.
-/

set_option autoImplicit false
noncomputable section
namespace E970
open Real Finset Filter

namespace CovAux

private def H (y : ℝ) : ℝ := ∑ n ∈ seg y, 1/(n:ℝ)

private lemma H_le {y : ℝ} (hy : 1 ≤ y) : H y ≤ 1 + log y := by
  have hs : seg y = Icc 1 ⌊y⌋₊ := by
    ext n
    simp only [seg, mem_Ioc, mem_Icc]; omega
  simpa only [H, hs, one_div, harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv,
    Rat.cast_natCast] using harmonic_floor_le_one_add_log y hy

private def weight (d n : ℕ) : ℝ := if d ∣ n then (d:ℝ) / n else 0

private lemma weight_nonneg (d n : ℕ) : 0 ≤ weight d n := by
  unfold weight
  split <;> positivity

/-- After writing `n = d*k` the weight is exactly `1/k`. -/
private lemma sum_weight_le {y : ℝ} (hy : 0 ≤ y) {d : ℕ} (hd : 0 < d) :
    ∑ n ∈ seg y, weight d n ≤ H y := by
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast Nat.succ_le_of_lt hd
  have hs : seg (y / d) ⊆ seg y := by
    intro k hk
    obtain ⟨hk0, hk'⟩ := mem_seg.mp hk
    exact mem_seg.mpr ⟨hk0, hk'.trans (div_le_self hy hd1)⟩
  have he (k : ℕ) : (d:ℝ) / ((d:ℝ)*k) = 1/(k:ℝ) := by
    rw [← div_div, div_self (by positivity)]
  unfold weight
  rw [← sum_filter, MassAux.sum_seg_dvd y hd]
  simp_rw [Nat.cast_mul, he]
  exact sum_le_sum_of_subset_of_nonneg hs fun _ _ _ ↦ by positivity

private lemma gcd_le_weights {y : ℝ} {m n : ℕ} (hm : m ∈ seg y) (hn : n ∈ seg y) :
    (Nat.gcd m n:ℝ) / ((m:ℝ)*n) ≤
      ∑ d ∈ seg y, 1/(d:ℝ) * (weight d m * weight d n) := by
  obtain ⟨hm0, hmy⟩ := mem_seg.mp hm
  have hn0 := (mem_seg.mp hn).1
  have hg := Nat.gcd_pos_of_pos_left n hm0
  have hgmem : Nat.gcd m n ∈ seg y := mem_seg.mpr ⟨hg,
    (Nat.cast_le.mpr (Nat.le_of_dvd hm0 (Nat.gcd_dvd_left m n))).trans hmy⟩
  calc
    _ = 1/(Nat.gcd m n:ℝ) * (weight (Nat.gcd m n) m * weight (Nat.gcd m n) n) := by
      simp only [weight, if_pos (Nat.gcd_dvd_left m n), if_pos (Nat.gcd_dvd_right m n)]
      field_simp
    _ ≤ _ := single_le_sum (f := fun d : ℕ ↦ 1/(d:ℝ) * (weight d m * weight d n))
      (fun d _ ↦ mul_nonneg (by positivity) (mul_nonneg (weight_nonneg d m) (weight_nonneg d n)))
      hgmem

private lemma sum_gcd_le {y : ℝ} (hy : 0 ≤ y) :
    ∑ m ∈ seg y, ∑ n ∈ seg y, (Nat.gcd m n:ℝ) / ((m:ℝ)*n) ≤ (H y)^3 := by
  calc
    _ ≤ ∑ m ∈ seg y, ∑ n ∈ seg y, ∑ d ∈ seg y, 1/(d:ℝ) * (weight d m * weight d n) :=
      sum_le_sum fun _ hm ↦ sum_le_sum fun _ hn ↦ gcd_le_weights hm hn
    _ = ∑ d ∈ seg y, 1/(d:ℝ) * (∑ m ∈ seg y, weight d m)^2 := by
      symm
      simp_rw [sq, sum_mul_sum, mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ ↦ sum_comm
    _ ≤ ∑ d ∈ seg y, 1/(d:ℝ) * (H y)^2 := by
      refine sum_le_sum fun d hd ↦ mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact pow_le_pow_left₀ (sum_nonneg fun m _ ↦ weight_nonneg d m)
        (sum_weight_le hy (mem_seg.mp hd).1) _
    _ = _ := by rw [← sum_mul, pow_succ' (H y) 2]; rfl

/-- A uniform estimate for any cutoff `y ≥ 1`, before absorbing logarithms. -/
lemma sum_cov_le_log {x y : ℝ} (hx : 0 ≤ x) (hy : 1 ≤ y) :
    ∑ m ∈ seg y, ∑ n ∈ seg y, |cov x m n| ≤ x * (1 + log y)^3 := by
  have hH : 0 ≤ H y := sum_nonneg fun _ _ ↦ by positivity
  calc
    _ ≤ ∑ m ∈ seg y, ∑ n ∈ seg y, x * ((Nat.gcd m n:ℝ) / ((m:ℝ)*n)) :=
      sum_le_sum fun _ hm ↦ sum_le_sum fun _ hn ↦ cov_le_gcd hx (mem_seg.mp hm).1 (mem_seg.mp hn).1
    _ = x * ∑ m ∈ seg y, ∑ n ∈ seg y, (Nat.gcd m n:ℝ) / ((m:ℝ)*n) := by simp_rw [mul_sum]
    _ ≤ x * (H y)^3 := mul_le_mul_of_nonneg_left (sum_gcd_le (zero_le_one.trans hy)) hx
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hH (H_le hy) _) hx

end CovAux

/-- The three harmonic factors together cost at most `x^(1/2)` eventually. -/
theorem cov_bound : CovBound := by
  have he : (0:ℝ) < 1/6 := by norm_num
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (isLittleO_log_rpow_atTop he).bound (show (0:ℝ) < 1/4 by norm_num),
    (tendsto_rpow_atTop he).eventually (eventually_ge_atTop 2)] with x hx hl hp
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hy : 1 ≤ x^2 := one_le_pow₀ hx
  have hlog : 1 + log (x^2) ≤ x^(1/6:ℝ) := by
    rw [Real.norm_of_nonneg (log_nonneg hx), Real.norm_of_nonneg (rpow_nonneg hx0.le _)] at hl
    rw [log_pow, Nat.cast_ofNat]
    linarith
  calc
    _ ≤ x * (1 + log (x^2))^3 := CovAux.sum_cov_le_log hx0.le hy
    _ ≤ x * (x^(1/6:ℝ))^3 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (add_nonneg zero_le_one (log_nonneg hy)) hlog _) hx0.le
    _ = x ^ (1.5:ℝ) := by
      rw [← rpow_mul_natCast hx0.le, show (1.5:ℝ) = 1 + 1/6 * (↑(3:ℕ) : ℝ) by norm_num,
        rpow_add hx0, rpow_one]

end E970
