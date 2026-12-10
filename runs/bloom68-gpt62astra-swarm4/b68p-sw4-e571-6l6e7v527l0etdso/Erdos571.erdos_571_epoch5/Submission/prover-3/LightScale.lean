import FormalConjecturesUtil

/-! # Scale estimates for the all-light upper bound -/

namespace Erdos571.LightScale

open Asymptotics Filter SimpleGraph

/-- Even if no `J`-free host exists, the extremal number on zero vertices is zero. -/
theorem extremalNumber_zero {W : Type*} (J : SimpleGraph W) : extremalNumber 0 J = 0 := by
  apply Nat.eq_zero_of_le_zero
  rw [← Fintype.card_fin 0, extremalNumber_le_iff]
  intro G _ _
  simpa using G.card_edgeFinset_le_card_choose_two

/-- An asymptotic upper bound with exponent `1 + β` holds at every order after
increasing its constant. No typeclass hypotheses on the forbidden graph are needed. -/
theorem extremalNumber_le_mul_rpow_of_isBigO {W : Type*} (J : SimpleGraph W)
    {β : ℝ} (hβ : 0 ≤ β)
    (hO : (fun n : ℕ => (extremalNumber n J : ℝ)) =O[atTop]
      (fun n : ℕ => (n : ℝ) ^ (1 + β))) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ m : ℕ, (extremalNumber m J : ℝ) ≤ A * (m : ℝ) ^ (1 + β) := by
  have hz (m : ℕ) (hm : (m : ℝ) ^ (1 + β) = 0) : (extremalNumber m J : ℝ) = 0 := by
    have hm' : (m : ℝ) = 0 := (Real.rpow_eq_zero m.cast_nonneg (by linarith : 1 + β ≠ 0)).mp hm
    have : m = 0 := by exact_mod_cast hm'
    simp [this, extremalNumber_zero]
  obtain ⟨B, hB⟩ := (isBigO_nat_atTop_iff hz).mp hO
  refine ⟨max 1 B, le_max_left _ _, fun m => ?_⟩
  have hp := Real.rpow_nonneg (Nat.cast_nonneg (α := ℝ) m) (1 + β)
  calc
    (extremalNumber m J : ℝ) ≤ B * (m : ℝ) ^ (1 + β) := by
      simpa only [Real.norm_natCast, Real.norm_of_nonneg hp] using hB m
    _ ≤ max 1 B * (m : ℝ) ^ (1 + β) := mul_le_mul_of_nonneg_right (le_max_right _ _) hp

/-- Move a fixed scale `B` out of the power (in the all-light count, `B = 2 * K`). -/
theorem factor_scaled_rpow {B d : ℝ} (hB : 0 ≤ B) (hd : 0 ≤ d) (C n p : ℝ) :
    C * n * (B * d) ^ p = (C * B ^ p) * n * d ^ p := by
  rw [Real.mul_rpow hB hd]
  ac_rfl

/-- Isolate the degree in a count with the fixed factors already absorbed into `C`.
The exponent `l + 2 - x` is the difference between the two degree exponents. -/
theorem degree_le_of_light_count {l : ℕ} {x C n d : ℝ} (hx : x < 1)
    (hC : 0 ≤ C) (hn : 0 ≤ n) (hd : 0 ≤ d)
    (hcount : d ^ (l + 3) ≤ C * n * d ^ (1 + x)) :
    d ≤ C ^ (1 / ((l : ℝ) + 2 - x)) * n ^ (1 / ((l : ℝ) + 2 - x)) := by
  rw [← Real.mul_rpow hC hn, one_div]
  rcases hd.eq_or_lt with rfl | hdpos
  · positivity
  have he : 0 < (l : ℝ) + 2 - x := by linarith [Nat.cast_nonneg (α := ℝ) l]
  apply (Real.le_rpow_inv_iff_of_pos hd (mul_nonneg hC hn) he).mpr
  rw [show (l : ℝ) + 2 - x = ((l + 3 : ℕ) : ℝ) - (1 + x) by push_cast; ring,
    Real.rpow_sub hdpos, Real.rpow_natCast]
  exact (div_le_iff₀ (Real.rpow_pos_of_pos hdpos _)).mpr hcount

/-- The all-light estimate with degree ratio `K`, displaying the new constant
independently of the host order `n` and degree `d`. -/
theorem degree_le_of_scaled_light_count {l : ℕ} {x K C n d : ℝ} (hx : x < 1)
    (hK : 0 ≤ K) (hC : 0 ≤ C) (hn : 0 ≤ n) (hd : 0 ≤ d)
    (hcount : d ^ (l + 3) ≤ C * n * (2 * K * d) ^ (1 + x)) :
    d ≤ (C * (2 * K) ^ (1 + x)) ^ (1 / ((l : ℝ) + 2 - x)) *
      n ^ (1 / ((l : ℝ) + 2 - x)) := by
  have hscale : 0 ≤ 2 * K := by positivity
  rw [factor_scaled_rpow hscale hd] at hcount
  exact degree_le_of_light_count hx (mul_nonneg hC (Real.rpow_nonneg hscale _)) hn hd hcount

end Erdos571.LightScale
