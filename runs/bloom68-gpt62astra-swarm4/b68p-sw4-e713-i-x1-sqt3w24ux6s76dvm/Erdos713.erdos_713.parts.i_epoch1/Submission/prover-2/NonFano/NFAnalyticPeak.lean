import Submission.NonFano.NFGeometryDefs

/-! # Numerical comparison with the padded frame peak

The scale convention is `n = m²`. The frame error polynomial has total
size at most `721*t*m⁸` before multiplication by the constant in FC. -/

namespace NonFano.Geo.Analytic

private lemma frame_error {b d m t : ℝ} (hm : 1 ≤ m) (ht : 0 ≤ t) (htm : 1 ≤ t*m)
    (hd : d ≤ 2*m) (hd0 : 0 ≤ d) (hb : b ≤ 40*t*m^4) :
    b*(m^4+d^4) + m^4*d^3 + m^2*d^5 + m^4 ≤ 721*t*m^8 := by
  have hm0 : 0 ≤ m := by linarith
  calc
    _ ≤ (40*t*m^4)*(m^4+(2*m)^4) + m^4*(2*m)^3 + m^2*(2*m)^5 + m^4 := by gcongr
    _ = 680*t*m^8 + 40*m^7 + m^4 := by ring
    _ ≤ 721*t*m^8 := by
      nlinarith only [mul_le_mul_of_nonneg_right htm (pow_nonneg hm0 7),
        pow_le_pow_right₀ hm (by decide : 4 ≤ 7)]

/-- With both `t` and `C*t` at most `10⁻²⁰`, FC clears the actual integer
threshold in FP. In particular the conclusion is relative to `n*D⁶`, not
just to `n⁴`. -/
lemma frame_peak {n D C b f : ℕ} {m t : ℝ} (hn : (n : ℝ) = m^2) (hm : 1 ≤ m)
    (ht : 0 ≤ t) (htm : 1 ≤ t*m) (hst : t ≤ 1/10^20) (hCt : (C : ℝ)*t ≤ 1/10^20)
    (hD : (D : ℝ) ≤ (1+2*t)*m) (hb : (b : ℝ) ≤ 40*t*m^4)
    (hF : n^4 ≤ f + C*(b*(n^2+D^4) + n^2*D^3 + n*D^5 + n^2)) :
    (10^15-1)*n*D^6 ≤ 10^15*f := by
  have hm0 : 0 ≤ m := by linarith
  have hd := hD.trans (mul_le_mul_of_nonneg_right (by linarith only [hst] : 1+2*t ≤ 2) hm0)
  have err := frame_error hm ht htm hd (Nat.cast_nonneg D) hb
  have fc : m^8 ≤ (f : ℝ) + C*((b:ℝ)*(m^4+(D:ℝ)^4) + m^4*(D:ℝ)^3 + m^2*(D:ℝ)^5 + m^4) := by
    have h := (Nat.cast_le (α := ℝ)).mpr hF
    push_cast at h; rw [hn] at h
    simpa only [← pow_mul, Nat.reduceMul] using h
  have hf : (1 - 1/10^16)*m^8 ≤ (f : ℝ) := by
    nlinarith only [fc, mul_le_mul_of_nonneg_left err (Nat.cast_nonneg C),
      mul_le_mul_of_nonneg_right hCt (pow_nonneg hm0 8), pow_nonneg hm0 8]
  have hD' := hD.trans (mul_le_mul_of_nonneg_right (by linarith only [hst] : 1+2*t ≤ 1+1/10^18) hm0)
  have hnum : ((10:ℝ)^15-1)*(1+1/10^18)^6 ≤ 10^15*(1-1/10^16) := by norm_num
  have peak : ((10:ℝ)^15-1)*n*(D:ℝ)^6 ≤ 10^15*(f:ℝ) := calc
    _ ≤ (10^15-1)*m^2*((1+1/10^18)*m)^6 := by rw [hn]; gcongr
    _ = ((10^15-1)*(1+1/10^18)^6)*m^8 := by ring
    _ ≤ (10^15*(1-1/10^16))*m^8 := mul_le_mul_of_nonneg_right hnum (pow_nonneg hm0 8)
    _ ≤ _ := by linarith only [hf]
  norm_num1 at peak ⊢
  exact_mod_cast peak

/-- Squaring the power-of-two window leaves room for the ceiling in `D`. -/
lemma square_window {n D k : ℕ} {m t : ℝ} (hn : (n : ℝ) = m^2) (hm : 0 ≤ m)
    (hst : t ≤ 1/10^20) (hlo : m ≤ D) (hhi : (D : ℝ) ≤ (1+2*t)*m)
    (hl : 9*D ≤ 10*2^k) (hr : 9*2^k ≤ 10*D) : 7*n ≤ 10*4^k ∧ 7*4^k ≤ 10*n := by
  have hl' : 9*(D:ℝ) ≤ 10*(2:ℝ)^k := by exact_mod_cast hl
  have hr' : 9*(2:ℝ)^k ≤ 10*(D:ℝ) := by exact_mod_cast hr
  have hhi' := hhi.trans (mul_le_mul_of_nonneg_right (by linarith only [hst] : 1+2*t ≤ 101/100) hm)
  have A : 9*m ≤ 10*(2:ℝ)^k := by linarith only [hlo,hl']
  have B : 9*(2:ℝ)^k ≤ 101/10*m := by linarith only [hr',hhi']
  have e : (4 : ℝ)^k = ((2 : ℝ)^k)^2 := by norm_num [sq, ← mul_pow]
  have L : 7*(n:ℝ) ≤ 10*(4:ℝ)^k := by
    rw [hn,e]; nlinarith only [pow_le_pow_left₀ (by positivity) A 2,sq_nonneg m]
  have R : 7*(4:ℝ)^k ≤ 10*(n:ℝ) := by
    rw [hn,e]; nlinarith only [pow_le_pow_left₀ (by positivity) B 2,sq_nonneg m]
  exact ⟨by exact_mod_cast L,by exact_mod_cast R⟩

end NonFano.Geo.Analytic
