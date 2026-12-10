import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos66
open Finset Real

/-- Entropy estimate for the finite profile table. The intersection `w` may be replaced
on the logarithmic side by any larger active set `v` having positive sizes there. -/
theorem profile_code_card_le {ι : Type*} (w v : Finset ι) (hw : w ⊆ v)
    (S C : ι → ℕ) (hS : ∀ s ∈ v, 1 ≤ S s) (hC : ∀ s ∈ v, 1 ≤ C s) (J : ℕ) :
    ((∏ s ∈ w, S s ^ 2 * (2*(1+4*C s^2)^2)^(4*J) : ℕ) : ℝ) ≤
      exp (2*(∑ s ∈ v, log (S s)) + (4*(J:ℝ)) *
        (8*(v.card:ℝ) + 4*∑ s ∈ v, log (C s))) := by
  classical
  let g (s : ι) := 2*log (S s) + (4*(J:ℝ))*(8+4*log (C s))
  have exp8 : (50 : ℝ) ≤ exp 8 := by
    have h := Real.add_one_le_exp 1
    have h8 : (2:ℝ)^8 ≤ exp 1 ^ 8 := pow_le_pow_left₀ (by norm_num) (by linarith) 8
    have heq : exp 8 = exp 1 ^ 8 := by rw [← exp_nat_mul]; norm_num
    rw [heq]; linarith [h8]
  have localB (s : ι) (hs : s ∈ v) :
      ((S s ^ 2 * (2*(1+4*C s^2)^2)^(4*J) : ℕ):ℝ) ≤ exp (g s) := by
    have hp : 0 < (S s:ℝ) := by exact_mod_cast (by have := hS s hs; omega : 0 < S s)
    have hc : 1 ≤ (C s:ℝ) := by exact_mod_cast hC s hs
    have hpC : 0 < (C s:ℝ) := zero_lt_one.trans_le hc
    have hbase : 2*(1+4*(C s:ℝ)^2)^2 ≤ exp (8+4*log (C s)) := by
      rw [exp_add, show (4:ℝ)*log (C s) = (4 : ℕ) * log (C s) by norm_num,
        exp_nat_mul, exp_log hpC]
      have hh : 1+4*(C s:ℝ)^2 ≤ 5*(C s:ℝ)^2 := by nlinarith
      calc
        _ ≤ 2*(5*(C s:ℝ)^2)^2 := by gcongr
        _ = 50*(C s:ℝ)^4 := by ring
        _ ≤ _ := by gcongr
    have hx := exp_nat_mul (log (S s)) 2
    simp only [Nat.cast_ofNat, exp_log hp] at hx
    have hy := exp_nat_mul (8+4*log (C s)) (4*J)
    push_cast at hy
    rw [show g s = _ by rfl, exp_add, hx, hy]
    push_cast; gcongr
  have gnon (s : ι) (hs : s ∈ v) : 0 ≤ g s := by
    have hs' : 0 ≤ log (S s) := log_nonneg (by exact_mod_cast hS s hs)
    have hc' : 0 ≤ log (C s) := log_nonneg (by exact_mod_cast hC s hs)
    dsimp [g]; positivity
  rw [Nat.cast_prod]
  calc
    _ ≤ ∏ s ∈ w, exp (g s) := Finset.prod_le_prod (fun _ _ ↦ by positivity) (fun s hs ↦ localB s (hw hs))
    _ = _ := (exp_sum _ _).symm
    _ ≤ exp (∑ s ∈ v, g s) := exp_le_exp.mpr (Finset.sum_le_sum_of_subset_of_nonneg hw (fun s hs _ ↦ gnon s hs))
    _ = _ := by
      congr 1; simp only [g, Finset.sum_add_distrib, ← Finset.mul_sum, sum_const, nsmul_eq_mul]; ring

end Erdos66
