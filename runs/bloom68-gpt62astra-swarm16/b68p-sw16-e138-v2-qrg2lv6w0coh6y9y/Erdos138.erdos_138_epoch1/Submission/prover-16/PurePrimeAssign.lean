import Submission.PrimeAssign
/-! Prime assignment at the pure-power parameters k=n¹³. -/
open Finset Filter Real
namespace Erdos138.PurePrimeAssign

private lemma poly_bound {A : ℝ} (hA : 0 < A) (B : ℕ) :
    ∀ᶠ n : ℕ in atTop, A * (n : ℝ)^B ≤ Real.exp ((1/4:ℝ)*n) := by
  have ht := (isLittleO_pow_exp_pos_mul_atTop B (show (0:ℝ)<1/4 by norm_num)).bound
    (c := 1/A) (by positivity)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually ht] with n hn
  rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ (n:ℝ)^B by positivity), Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _), one_div_mul_eq_div, le_div_iff₀ hA, mul_comm] at hn
  exact hn

/-- Pure-power prime assignment, uniform in label type, E and raw label word. -/
theorem large {C : ℝ} (hC : 0 < C) :
    ∀ᶠ n : ℕ in atTop, ∀ {α : Type*} [Fintype α] [DecidableEq α]
      (F : Finset (Fin (n^13) → α)) {H : ℕ}, 1 ≤ H →
      (F.card : ℝ) ≤ Real.exp (C * (n:ℝ)^7) → (H:ℝ) ≤ Real.exp (C * (n:ℝ)^7) →
      ∃ ell : α → ℕ, (∀ i, (ell i).Prime ∧ 2^(n^4) < ell i ∧ ell i ≤ 2^(2*n^4)) ∧
      ∀ w ∈ F, ∀ E : ℕ, 0 < E → E ≤ H →
        ((univ.image w).filter fun i => ell i ∣ E).card < n^4 := by
  filter_upwards [poly_bound (A:=2*C) (by positivity) 20, eventually_ge_atTop 10,
    tendsto_natCast_atTop_atTop.eventually_gt_atTop (8*C)] with n hn hn10 hn8
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hn0 : (0:ℝ) < n := by positivity
  intro α _ _ F H hH hF hHH
  have he : 1024 ≤ 2^(n^4) := by
    calc 1024 = 2^10 := by norm_num
         _ ≤ 2^(n^4) := Nat.pow_le_pow_right (by decide) (hn10.trans (Nat.le_self_pow (by decide) _))
  have hlog : Real.log H ≤ C * (n:ℝ)^7 := (Real.log_le_iff_le_exp (by exact_mod_cast hH)).mpr hHH
  have hp1 : (n:ℝ) ≤ (n:ℝ)^4 := by simpa using (pow_le_pow_right₀ hn1 (show 1 ≤ 4 by decide))
  have hnum : ((n^13:ℕ):ℝ)*(2*Real.log H) ≤ Real.exp ((n:ℝ)^4/4) := calc
    _ ≤ 2*C*(n:ℝ)^20 := by push_cast; nlinarith [mul_le_mul_of_nonneg_left hlog (show (0:ℝ) ≤ 2*(n:ℝ)^13 by positivity)]
    _ ≤ _ := hn.trans (Real.exp_le_exp.mpr (by linarith))
  have hlog2 : (1:ℝ)/2 ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)
    norm_num at h ⊢; linarith
  have hden : Real.exp ((n:ℝ)^4/2) ≤ ((2^(n^4):ℕ):ℝ) := by
    push_cast
    nth_rw 2 [← Real.exp_log (by norm_num : (0:ℝ)<2)]
    rw [← Real.exp_nat_mul]
    push_cast
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_left hlog2 (show (0:ℝ) ≤ (n:ℝ)^4 by positivity)]
  have hrat : (((n^13:ℕ):ℝ)*(2*Real.log H)/((2^(n^4):ℕ):ℝ)) ≤ Real.exp (-((n:ℝ)^4/4)) := by
    calc
      _ ≤ Real.exp ((n:ℝ)^4/4)/Real.exp ((n:ℝ)^4/2) := by
        apply div_le_div₀ (by positivity) hnum (Real.exp_pos _) hden
      _ = _ := by rw [← Real.exp_sub]; congr 1; ring
  have hsmall : (F.card:ℝ)*H*((n^13:ℕ)*(2*Real.log H)/((2^(n^4):ℕ):ℝ))^(n^4) < 1 := by
    calc
      _ ≤ Real.exp (C*(n:ℝ)^7)*Real.exp (C*(n:ℝ)^7)*Real.exp (-((n:ℝ)^4/4))^(n^4) := by gcongr
      _ = Real.exp ((n:ℝ)^7 * (2*C - n/4)) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]; push_cast; ring_nf
      _ < 1 := Real.exp_lt_one_iff.mpr (mul_neg_of_pos_of_neg (by positivity) (by linarith))
  obtain ⟨ell,hp,hh⟩ := Erdos138.PrimeSupport.exists_prime_word F he hH hsmall
  exact ⟨ell,fun i => ⟨(hp i).1,(hp i).2.1, (hp i).2.2.trans_eq (by rw [← pow_mul, Nat.mul_comm])⟩,hh⟩

end Erdos138.PurePrimeAssign
