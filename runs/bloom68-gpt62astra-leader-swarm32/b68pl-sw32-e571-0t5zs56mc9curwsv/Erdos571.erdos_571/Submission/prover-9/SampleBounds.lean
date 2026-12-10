import FormalConjecturesUtil
/-! Lower bounds from multiplicative samples of extremal numbers. -/
open Filter SimpleGraph Asymptotics
namespace Erdos571
theorem extremalNumber_le_const_of_le_multiple {V : Type*} (H : SimpleGraph V)
    {n m : ℕ} (hn : 2 ≤ n) (hnm : n ≤ m) {D : ℝ} (hm : (m : ℝ) ≤ D * n) :
    (extremalNumber m H : ℝ) ≤ (2 * D ^ 2) * extremalNumber n H := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) ≤ n := by positivity
  have hm0 : (0 : ℝ) ≤ m := by positivity
  have hc : (0 : ℝ) < n.choose 2 := by exact_mod_cast Nat.choose_pos hn
  have hd : (m.choose 2 : ℝ) ≤ (2 * D ^ 2) * n.choose 2 := by
    calc (m.choose 2 : ℝ) ≤ (m : ℝ) ^ 2 / 2 := by rw [Nat.cast_choose_two]; nlinarith
      _ ≤ (D * n) ^ 2 / 2 := by gcongr
      _ ≤ (2 * D ^ 2) * n.choose 2 := by
        rw [Nat.cast_choose_two]; nlinarith [mul_nonneg (sq_nonneg D) (mul_nonneg hn0 (sub_nonneg.mpr hn'))]
  have hc' : (0 : ℝ) < m.choose 2 := by exact_mod_cast Nat.choose_pos (hn.trans hnm)
  have h := antitoneOn_extremalNumber_div_choose_two H hn (hn.trans hnm) hnm
  simp only at h
  replace h := (div_le_div_iff₀ hc' hc).mp h
  apply le_of_mul_le_mul_right (a := (n.choose 2 : ℝ)) _ hc
  calc _ ≤ (extremalNumber n H : ℝ) * m.choose 2 := h
       _ ≤ (extremalNumber n H : ℝ) * ((2 * D ^ 2) * n.choose 2) := by gcongr
       _ = _ := by ring

theorem rpow_isBigO_extremalNumber_of_samples {V : Type*} (H : SimpleGraph V)
    {x D B : ℝ} (hx : 0 ≤ x) (hB : 0 ≤ B)
    (hs : ∀ᶠ n : ℕ in atTop, ∃ m : ℕ, n ≤ m ∧ (m : ℝ) ≤ D * n ∧
            (m : ℝ)^x ≤ B * extremalNumber m H) :
    (fun n : ℕ ↦ (n : ℝ)^x) =O[atTop] (fun n ↦ (extremalNumber n H : ℝ)) := by
  refine isBigO_iff.mpr ⟨B * (2 * D ^ 2), ?_⟩
  filter_upwards [hs, eventually_ge_atTop (2:ℕ)] with n hs hn
  obtain ⟨m, hnm, hmD, h'⟩ := hs
  simp only [Real.norm_eq_abs]
  rw [abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _), abs_of_nonneg (Nat.cast_nonneg _)]
  calc (n:ℝ)^x ≤ (m:ℝ)^x := Real.rpow_le_rpow (by positivity) (by exact_mod_cast hnm) hx
       _ ≤ B * extremalNumber m H := h'
       _ ≤ B * ((2 * D ^ 2) * extremalNumber n H) := by
         gcongr; exact extremalNumber_le_const_of_le_multiple H hn hnm hmD
       _ = _ := by ring

theorem rpow_isBigO_extremalNumber_of_pow {V : Type*} (H : SimpleGraph V)
    {x B : ℝ} (hx : 0 ≤ x) (hB : 0 ≤ B) (A b : ℕ) (hA : 1 ≤ A) (hb : 1 < b)
    (hs : ∀ᶠ k : ℕ in atTop,
       (↑(A * b^k) : ℝ)^x ≤ B * extremalNumber (A * b^k) H) :
    (fun n : ℕ ↦ (n : ℝ)^x) =O[atTop] (fun n ↦ (extremalNumber n H : ℝ)) := by
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp hs
  apply rpow_isBigO_extremalNumber_of_samples H hx hB (D := A * b)
  filter_upwards [eventually_ge_atTop (b^k₀), eventually_ge_atTop 1] with n hn hn1
  let k := (Nat.log b n).succ
  have hk : k₀ ≤ k := Nat.le_trans (Nat.le_log_of_pow_le hb hn) (Nat.le_succ _)
  refine ⟨A * b^k, ?_, ?_, hk₀ k hk⟩
  · calc n ≤ b^k := (Nat.lt_pow_succ_log_self hb n).le
         _ ≤ A * b^k := Nat.le_mul_of_pos_left _ hA
  · have hp := Nat.pow_log_le_self b (show n ≠ 0 by omega)
    change ((A * b^((Nat.log b n).succ) : ℕ) : ℝ) ≤ _
    push_cast
    rw [pow_succ]
    calc (A:ℝ) * (b ^ Nat.log b n * (b:ℝ)) ≤ (A:ℝ) * (n * (b:ℝ)) := by
           gcongr; exact_mod_cast hp
         _ = _ := by ring
end Erdos571
