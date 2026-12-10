import Submission.PolyBase

/-! # Absorbing the single factor 2 and bounding the height -/

namespace Erdos126.Poly
open Finset Real
private lemma odd_val_log_le {D : ℝ} (hD : 0 ≤ D) {p e : ℕ} (hp : 3 ≤ p)
    (he : (e : ℝ) * log (p : ℝ) ≤ D + log 2) :
    (e : ℝ) * log (p : ℝ) ≤ 3 * D := by
  by_cases he0 : e = 0
  · simp [he0, hD]
  have hl : 3 * log 2 ≤ 2 * log (p : ℝ) := by
    have h8 : (2 : ℝ)^3 ≤ (p : ℝ)^2 := by
      have hp' : (3 : ℝ) ≤ p := by exact_mod_cast hp
      nlinarith
    have hlog := Real.log_le_log (show 0 < (2:ℝ)^3 by norm_num) h8
    simpa only [Real.log_pow, Nat.cast_ofNat] using hlog
  have hp0 : 0 ≤ log (p : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p))
  have he' : (1 : ℝ) ≤ e := by exact_mod_cast (by omega : 1 ≤ e)
  have hw : log (p : ℝ) ≤ (e:ℝ) * log (p:ℝ) := le_mul_of_one_le_left hp0 he'
  linarith

theorem kernel_height_absorb (S : Finset ℕ) {M c : ℕ} {D : ℝ}
    (hS : ∀ p ∈ S, p.Prime)
    (hMc : log (M:ℝ) ≤ log (c:ℝ) + D + log 2)
    (hrough : log (c:ℝ) ≤ (∑ p ∈ S, wt p c) + D + log 2)
    (hsingle : ∀ p ∈ S, wt p c ≤ D + log 2)
    (hD : 0 ≤ D) : ht M ≤ (3 * (S.card:ℝ) + 2) * D + 4 * log 2 := by
  unfold ht
  push_cast
  simp only [wt] at hrough hsingle
  have h2 : (0:ℝ) ≤ log 2 := log_nonneg (by norm_num)
  have hsum : ∑ p ∈ S, (c.factorization p : ℝ) * log p ≤ 3 * S.card * D + log 2 := by
    calc ∑ p ∈ S, (c.factorization p : ℝ) * log p
        ≤ ∑ p ∈ S, (3*D + if p = 2 then log 2 else 0) := Finset.sum_le_sum fun p hp ↦ by
          split_ifs with h
          · linarith [hsingle p hp]
          · rw [add_zero]; exact odd_val_log_le hD (by have := (hS p hp).two_le; omega) (hsingle p hp)
      _ ≤ _ := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_ite_eq']
        by_cases h : 2 ∈ S <;> simp [h] <;> nlinarith
  by_cases hM : M = 0
  · simp only [hM, Nat.cast_zero, mul_zero, log_zero]
    positivity
  rw [log_mul (by norm_num) (by exact_mod_cast hM)]
  linarith

lemma small_max_of_height (M k : ℕ) (hM : 0 < M)
    (h : Real.log (2*(M:ℝ)) ≤ (3*(k:ℝ)+2) * ((k:ℝ)*
      (Real.log (2*(M:ℝ))/(20*((k:ℝ)+1)^2))) + 4*Real.log 2) : M ≤ 128 := by
  let H := Real.log (2*(M:ℝ))
  have hM' : (1:ℝ) ≤ M := by exact_mod_cast hM
  have hH : 0 ≤ H := Real.log_nonneg (by nlinarith : (1:ℝ) ≤ 2*M)
  change H ≤ (3*(k:ℝ)+2) * ((k:ℝ) * (H / (20*((k:ℝ)+1)^2))) + 4*Real.log 2 at h
  have hden : (0 : ℝ) < 20*((k:ℝ)+1)^2 := by positivity
  have hk : (3*(k:ℝ)+2)*k*2 ≤ 20*((k:ℝ)+1)^2 := by nlinarith
  have hhalf : (3*(k:ℝ)+2) * ((k:ℝ) * (H/(20*((k:ℝ)+1)^2))) ≤ H/2 := by
    rw [← mul_div_assoc, ← mul_div_assoc, div_le_div_iff₀ hden (by norm_num)]
    nlinarith [mul_le_mul_of_nonneg_right hk hH]
  have hfinal : Real.log (2*(M:ℝ)) ≤ 8*Real.log 2 := by change H ≤ _; linarith
  have hlog : Real.log (2*(M:ℝ)) ≤ Real.log ((2 : ℝ)^8) := by
    simpa only [Real.log_pow, Nat.cast_ofNat] using hfinal
  have hle := (Real.log_le_log_iff (by positivity : (0 : ℝ) < 2*M) (by norm_num)).mp hlog
  norm_num at hle
  exact_mod_cast (by linarith : (M:ℝ) ≤ 128)
end Erdos126.Poly
