import FormalConjecturesUtil
import Submission.Proof.NaturalIE10

/-!
# Harmonic mass on the multiples of a positive integer

We compare the harmonic sum on `(X, Y]` restricted to multiples of `d` with
`log (Y / X) / d`. After division by `d`, either scaled endpoint can lie below one.
-/

set_option autoImplicit true
set_option relaxedAutoImplicit true


namespace Erdos970.Long10

open Finset

/-- Bound the remainder at one real endpoint, relative to Euler's constant. -/
private lemma harmonic_endpoint {t δ : ℝ} (ht : 0 < t) (hδ : 0 < δ) (hδ₁ : δ ≤ 1) :
    |(harmonic ⌊t⌋₊ : ℝ) - Real.log t - Real.eulerMascheroniConstant| ≤
      (5 / δ) * t ^ (-δ) := by
  have hc : 2 ≤ 5 / δ := (le_div_iff₀ hδ).mpr (by linarith)
  by_cases ht₁ : 1 ≤ t
  · have hn := Nat.floor_pos.mpr ht₁
    have hn' : 0 < (⌊t⌋₊ : ℝ) := by exact_mod_cast hn
    have hlo := Real.eulerMascheroniSeq_lt_eulerMascheroniConstant ⌊t⌋₊
    have hhi := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' ⌊t⌋₊
    simp only [Real.eulerMascheroniSeq] at hlo
    simp only [Real.eulerMascheroniSeq', hn.ne', if_false] at hhi
    have htlo := Real.log_le_log hn' (Nat.floor_le ht.le)
    have hthi := Real.log_le_log ht (Nat.lt_floor_add_one t).le
    have hgap : Real.log ((⌊t⌋₊ : ℝ) + 1) - Real.log ⌊t⌋₊ ≤ (⌊t⌋₊ : ℝ)⁻¹ := calc
      _ = Real.log (((⌊t⌋₊ : ℝ) + 1) / ⌊t⌋₊) := (Real.log_div (by positivity) hn'.ne').symm
      _ ≤ ((⌊t⌋₊ : ℝ) + 1) / ⌊t⌋₊ - 1 := Real.log_le_sub_one_of_pos (by positivity)
      _ = _ := by field_simp; ring
    calc
      _ ≤ (⌊t⌋₊ : ℝ)⁻¹ := abs_le.mpr ⟨by linarith, by linarith⟩
      _ ≤ 2 * t⁻¹ := by
        rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ hn' ht]
        linarith [Nat.div_two_lt_floor ht₁]
      _ ≤ 2 * t ^ (-δ) := by
        rw [← Real.rpow_neg_one]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ht₁ (by linarith))
          (by norm_num)
      _ ≤ _ := mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg ht.le _)
  · have htlt := lt_of_not_ge ht₁
    simp only [Nat.floor_eq_zero.mpr htlt, harmonic_zero, Rat.cast_zero, zero_sub]
    have hp : 1 ≤ t ^ (-δ) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht htlt.le (neg_nonpos.mpr hδ.le)
    have hlog := Real.log_le_rpow_div (inv_nonneg.mpr ht.le) hδ
    rw [Real.log_inv, ← Real.rpow_neg_eq_inv_rpow] at hlog
    have hlarge : 1 ≤ (5 / δ) * t ^ (-δ) := by
      simpa using mul_le_mul (show (1 : ℝ) ≤ 5 / δ by linarith) hp zero_le_one (by positivity)
    have hmajor : t ^ (-δ) / δ ≤ (5 / δ) * t ^ (-δ) := by
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (by linarith) hδ.le
    exact abs_le.mpr
      ⟨by linarith [Real.log_nonpos ht.le htlt.le, Real.eulerMascheroniConstant_lt_two_thirds],
       by linarith [Real.one_half_lt_eulerMascheroniConstant]⟩

/-- Express a half-open harmonic sum as a difference of ordinary harmonic numbers. -/
private lemma harmonic_Ioc {a b : ℕ} (hab : a ≤ b) :
    (∑ n ∈ Ioc a b, (n : ℝ)⁻¹) = (harmonic b : ℝ) - harmonic a := by
  have h (n : ℕ) : (harmonic n : ℝ) = ∑ i ∈ Ioc 0 n, (i : ℝ)⁻¹ := by
    simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast,
      show Icc 1 n = Ioc 0 n from Finset.Icc_succ_left_eq_Ioc _ _]
  rw [h a, h b]
  linarith only [sum_Ioc_consecutive (fun n : ℕ ↦ (n : ℝ)⁻¹) (Nat.zero_le a) hab]

private lemma harmonic_interval {x y δ : ℝ} (hx : 0 < x) (hxy : x ≤ y)
    (hδ : 0 < δ) (hδ₁ : δ ≤ 1) :
    |(∑ n ∈ Ioc ⌊x⌋₊ ⌊y⌋₊, (n : ℝ)⁻¹) - Real.log (y / x)| ≤ (10 / δ) * x ^ (-δ) := by
  have hy := hx.trans_le hxy
  rw [harmonic_Ioc (Nat.floor_le_floor hxy), Real.log_div hy.ne' hx.ne', sub_sub_sub_comm]
  calc
    _ ≤ |(harmonic ⌊y⌋₊ : ℝ) - Real.log y - Real.eulerMascheroniConstant| +
        |Real.eulerMascheroniConstant - ((harmonic ⌊x⌋₊ : ℝ) - Real.log x)| := abs_sub_le _ _ _
    _ ≤ (5 / δ) * y ^ (-δ) + (5 / δ) * x ^ (-δ) := by
      rw [abs_sub_comm Real.eulerMascheroniConstant]
      exact add_le_add (harmonic_endpoint hy hδ hδ₁) (harmonic_endpoint hx hδ hδ₁)
    _ ≤ (5 / δ) * x ^ (-δ) + (5 / δ) * x ^ (-δ) :=
      add_le_add (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hx hxy (neg_nonpos.mpr hδ.le)) (by positivity)) le_rfl
    _ = _ := by ring

/-- Multiplication by `d` bijects the scaled interval with the selected multiples. -/
private lemma sum_multiples_Ioc (a b : ℕ) {d : ℕ} (hd : 0 < d) :
    (∑ n ∈ Ioc a b with d ∣ n, (n : ℝ)⁻¹) =
      (∑ m ∈ Ioc (a / d) (b / d), (m : ℝ)⁻¹) / d := by
  have hset : (Ioc a b).filter (d ∣ ·) = (Ioc (a / d) (b / d)).image (fun m ↦ m * d) := by
    ext n
    simp only [mem_filter, mem_image, mem_Ioc, Nat.div_lt_iff_lt_mul hd, Nat.le_div_iff_mul_le hd]
    constructor
    · rintro ⟨hn, hdvd⟩
      exact ⟨n / d, by simpa only [Nat.div_mul_cancel hdvd] using hn, Nat.div_mul_cancel hdvd⟩
    · rintro ⟨m, hm, rfl⟩
      exact ⟨hm, Nat.dvd_mul_left d m⟩
  rw [hset, sum_image (fun _ _ _ _ h ↦ Nat.mul_right_cancel hd h), sum_div]
  simp only [Nat.cast_mul, mul_inv, div_eq_mul_inv]

/-- The reciprocal mass of the multiples of `d` in the real interval `(X, Y]`,
with an error uniform in `d` even when the scaled interval starts below one. -/
theorem multiple_harmonic {X Y : ℝ} {d : ℕ} {δ : ℝ}
    (hX : 1 ≤ X) (hXY : X ≤ Y) (hd : 0 < d) (hδ : 0 < δ) (hδ₁ : δ ≤ 1) :
    |(∑ n ∈ Finset.Ioc ⌊X⌋₊ ⌊Y⌋₊ with d ∣ n, (n : ℝ)⁻¹) - Real.log (Y / X) / (d : ℝ)| ≤
      (10 / δ) * X ^ (-δ) * (d : ℝ) ^ (-1 + δ) := by
  have hX' : 0 < X := zero_lt_one.trans_le hX
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have h := harmonic_interval (div_pos hX' hd') (div_le_div_of_nonneg_right hXY hd'.le) hδ hδ₁
  rw [div_div_div_cancel_right₀ hd'.ne'] at h
  rw [sum_multiples_Ioc _ _ hd, ← Nat.floor_div_natCast X d, ← Nat.floor_div_natCast Y d,
    ← sub_div, abs_div, abs_of_pos hd']
  calc
    _ ≤ (10 / δ) * (X / d) ^ (-δ) / d := div_le_div_of_nonneg_right h hd'.le
    _ = _ := by
      rw [Real.div_rpow hX'.le hd'.le, Real.rpow_neg hd'.le δ, div_inv_eq_mul,
        show -1 + δ = δ - 1 by ring, Real.rpow_sub_one hd'.ne']
      ring

end Erdos970.Long10
