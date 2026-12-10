import Submission.TriCRTOfficial

/-! Signed/unsigned cyclic projection agreement and the final elementary numerical
comparison for the row mass in §4. No estimate for four-cycle tails is asserted. -/
namespace Erdos773.TriCRT
open Finset
open scoped BigOperators
noncomputable section
variable {s : ℕ} [NeZero s]

/-- Right side is definitionally f191 `FlatTableFourier.coeff A (e*k)`. -/
lemma coeff_dft (e : ℤˣ) (A : ZMod s → ℂ) (k : ZMod s) : coeff e A k =
    (s:ℂ)⁻¹ * ZMod.dft A ((↑(e:ℤ):ZMod s)*k) := by
  simp only [coeff,wave,ZMod.dft_apply,smul_eq_mul,div_eq_mul_inv]
  rw [mul_comm _ (s:ℂ)⁻¹]; congr 1; apply sum_congr rfl; intro i _
  rw [mul_comm (A i)]; congr 2; ring

lemma coeff_unsigned (e : ℤˣ) (A : ZMod s → ℂ) (k : ZMod s) : coeff e A k =
    coeff 1 A ((↑(e:ℤ):ZMod s)*k) := by simp only [coeff_dft,Units.val_one,Int.cast_one,one_mul]

/-- The top TABLE, not only its norm, is insensitive to changing the sign convention. -/
theorem top_eq_unsigned (e : ℤˣ) (A : ZMod s → ℂ) (τ : ℝ) : top e A τ = top 1 A τ := by
  have ht : coeff e (top e A τ) = coeff e (top 1 A τ) := by
    funext k; rw [coeff_unsigned e (top 1 A τ), coeff_top, coeff_top, coeff_unsigned e A]
  funext r; rw [← synth_coeff e (top e A τ) r,ht,synth_coeff]

/-- From the paper's energy budget A and squared-tail upper bounds, the explicit mass
in `bounded_frame_peaks` is ≥r⁻³. Use L=27K⁴, r=10A/min(1,ρ), τ=r⁻¹⁶⁰. -/
theorem retained_mass {r A ρ L E : ℝ} (hr : 2 ≤ r) (hA : 1 ≤ A) (hL : 0 < L) (hLA : L^3 ≤ A)
    (hρ' : ρ ≤ 1) (hR : 10*A ≤ r*ρ)
    (hE : E ≤ 3*A*(1/r^160+1/r^140)) :
    1/r^3 ≤ ρ^2/(4*L^3) - E*r^106 := by
  have h1 : 1 ≤ r := by linarith
  have hp : 0 < r := by linarith
  have ha : A ≤ r := by have := mul_le_mul_of_nonneg_left hρ' hp.le; linarith
  have hl : (1/r^160:ℝ) ≤ 1/r^140 := one_div_le_one_div_of_le (pow_pos hp _) (pow_le_pow_right₀ h1 (by decide))
  have h6 : 6 ≤ r^30 := (by norm_num : (6:ℝ) ≤ 2^30).trans (pow_le_pow_left₀ (by norm_num) hr _)
  have h₁ : E*r^106 ≤ 1/r^3 := by
    apply (mul_le_mul_of_nonneg_right hE (pow_nonneg hp.le _)).trans
    calc
      _ ≤ 3*r*(1/r^140+1/r^140)*r^106 := by gcongr
      _ = 6/r^33 := by field_simp; norm_num
      _ ≤ _ := by apply (div_le_div_iff₀ (pow_pos hp _) (pow_pos hp _)).mpr
                  nlinarith [mul_le_mul_of_nonneg_right h6 (pow_nonneg hp.le 3)]
  have h₂ : 2/r^3 ≤ ρ^2/(4*L^3) := by
    apply (div_le_div_iff₀ (pow_pos hp _) (by positivity)).mpr
    have H := pow_le_pow_left₀ (by positivity : 0 ≤ 10*A) hR 2
    have h := mul_le_mul_of_nonneg_right (show r^2 ≤ r^3 from pow_le_pow_right₀ h1 (by decide)) (sq_nonneg ρ)
    nlinarith [mul_self_le_mul_self (by norm_num : 0 ≤ (1:ℝ)) hA, mul_self_le_mul_self (show 0 ≤ A by linarith) (show A ≤ 2*A by linarith), sq_nonneg (A-1)]
  rw [show 2/r^3 = 1/r^3+1/r^3 by ring] at h₂; linarith

end
end Erdos773.TriCRT
