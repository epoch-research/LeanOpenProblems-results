import Submission.Scene184

/-! Quantitative estimates for deterministic smoothing. The weight remaining in a key,
multiplied by `exp (n / rate t)`, never increases after the key's `n` charges. -/
namespace EG184.Smoothing

set_option exponentiation.threshold 4096

noncomputable abbrev rate (t : ℕ) : ℝ := (t : ℝ)^200
noncomputable abbrev volume (t : ℕ) : ℝ := 2*(t : ℝ)^1000

/-- A loss of more than `w / rate t` pays for one unit of exponential decay. -/
theorem exp_cut {t : ℕ} (ht : 0 < t) {w f w' : ℝ} (hw : 0 ≤ w)
    (hbad : w < rate t * f) (hloss : w' + f ≤ w) :
    w' * Real.exp (1 / rate t) ≤ w := by
  have hb : 0 < rate t := pow_pos (Nat.cast_pos.mpr ht) _
  have hf : w / rate t < f := (div_lt_iff₀ hb).mpr (mul_comm (rate t) f ▸ hbad)
  apply (le_div_iff₀ (Real.exp_pos _)).mp
  calc
    w' ≤ w * (1 - 1 / rate t) := by rw [mul_sub, mul_one, mul_one_div]; linarith
    _ ≤ w * Real.exp (-(1 / rate t)) := by
      apply mul_le_mul_of_nonneg_left _ hw
      linarith only [Real.add_one_le_exp (-(1 / rate t))]
    _ = _ := by simp only [Real.exp_neg, div_eq_mul_inv]

/-- The trigger before incrementing the counter must have counter strictly below the cap.
This also handles the final charge if it empties the class. -/
theorem trigger_lt {t n : ℕ} (ht : 10000 ≤ t) {w : ℝ} (hlo : (volume t)⁻¹ ≤ w)
    (hcap : w * Real.exp ((n : ℝ) / rate t) ≤ (volume t)^3) : n < t^202 := by
  have ht' : (10000 : ℝ) ≤ t := by exact_mod_cast ht
  have htpos : 0 < (t : ℝ) := by linarith
  have hN : 0 < volume t := mul_pos (by norm_num) (pow_pos htpos _)
  have hb : 0 < rate t := pow_pos htpos _
  have hdiv : Real.exp ((n : ℝ) / rate t) / volume t ≤ (volume t)^3 := by
    rw [div_eq_inv_mul]; exact (mul_le_mul_of_nonneg_right hlo (Real.exp_nonneg _)).trans hcap
  have he : Real.exp ((n : ℝ) / rate t) ≤ (volume t)^4 :=
    (div_le_iff₀ hN).mp hdiv
  have hlog := (Real.le_log_iff_exp_le (pow_pos hN 4)).mpr he
  rw [volume, Real.log_pow, Real.log_mul (by norm_num) (pow_pos htpos 1000).ne',
    Real.log_pow] at hlog
  norm_num only [Nat.cast_ofNat] at hlog
  have hquad : (n : ℝ) / rate t < (t : ℝ)^2 := by
    nlinarith only [hlog, Real.log_le_self (by norm_num : (0 : ℝ) ≤ 2),
      Real.log_le_self htpos.le, mul_nonneg htpos.le (sub_nonneg.mpr ht'), ht']
  have hi := (div_lt_iff₀ hb).mp hquad
  change (n : ℝ) < (t : ℝ)^2 * (t : ℝ)^200 at hi
  rw [← pow_add] at hi
  exact_mod_cast hi

theorem exp_increment {b w w' M : ℝ} {n : ℕ} (hcut : w' * Real.exp (1 / b) ≤ w)
    (hcap : w * Real.exp ((n : ℝ) / b) ≤ M) :
    w' * Real.exp (((n + 1 : ℕ) : ℝ) / b) ≤ M := by
  rw [Nat.cast_add_one, add_comm (n : ℝ), add_div, Real.exp_add, ← mul_assoc]
  exact (mul_le_mul_of_nonneg_right hcut (Real.exp_nonneg _)).trans hcap

end EG184.Smoothing
