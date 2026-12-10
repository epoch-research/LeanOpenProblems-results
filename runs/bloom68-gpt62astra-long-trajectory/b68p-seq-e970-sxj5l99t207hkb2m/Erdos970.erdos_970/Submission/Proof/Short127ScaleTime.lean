import Submission.Proof.Short127ScaleBudget

/-! # Subpower times log-power is small compared to the owner dyad -/
namespace Erdos970.Research.Short127
open Real Filter
noncomputable section

/-- If `u=exp(η L)`, `D≤u`, `Y≤u²`, `P≥u⁸`, `V≤X≤u` and `u≥20X⁶`,
then the comparison error is at most `X⁻⁶`. Positive slack remains in the
exponent for an explicit power saving. -/
theorem error_margin {u P D V Y X : ℝ} (xu : 1≤X) (uu : 2≤u) (px : X≤u) (pp : u^8≤P)
    (dp : 0≤D) (dmax : D≤u) (_vn : 0≤V) (vmax : V≤X) (_yn : 0≤Y) (ymax : Y≤u^2)
    (room : 20*X^6≤u) :
    2*Y ≤ P ∧ (1+V+8*Y)*(2*D)/P ≤ 1/X^6 ∧ (1+V+8*Y)*(2*D)/P ≤ 20/u^5 := by
  have up : 0<u := by linarith
  have p0 := (pow_pos up 8).trans_le pp
  have u1 : 1≤u := by linarith
  have u2 : u≤u^2 := le_self_pow₀ u1 (by decide)
  have b : 1+V+8*Y ≤ 10*u^2 := by linarith only [u2,u1,px,vmax,ymax]
  have e : (1+V+8*Y)*(2*D)/P ≤ 20/u^5 := calc
    _ ≤ (10*u^2)*(2*u)/u^8 := div_le_div₀ (by positivity) (mul_le_mul b (by linarith only [dmax]) (by positivity) (by positivity)) (pow_pos up _) pp
    _ = _ := by field_simp; ring
  refine ⟨?_,e.trans ?_,e⟩
  · calc _ ≤ u^3 := by nlinarith only [mul_le_mul_of_nonneg_right uu (sq_nonneg u),ymax]
         _ ≤ P := (pow_le_pow_right₀ u1 (show 3≤8 by decide)).trans pp
  · rw [div_le_div_iff₀ (pow_pos up _) (by positivity)]; linarith only [room,le_self_pow₀ u1 (show 5≠0 by decide)]

/-- One scalar asymptotic fact used for all log powers, uniformly in the finite data. -/
theorem exp_room (e : ℕ) (η : ℝ) (ep : 0<η) : ∀ᶠ L : ℝ in atTop, 20*(L^e)^6 ≤ exp (η*L) := by
  filter_upwards [(tendsto_exp_mul_div_rpow_atTop ((e*6:ℕ):ℝ) η ep).eventually_ge_atTop 20,
    eventually_gt_atTop (0:ℝ)] with L h lp
  rw [rpow_natCast] at h
  rw [← pow_mul]; exact (le_div_iff₀ (pow_pos lp _)).mp h

/-- Coarsening any fixed real exponent to an integer with one spare power for
constants. -/
theorem absorb {e : ℕ} {a C L : ℝ} (hl : 1≤L) (hc : C≤L) (he : a+1≤e) : C*L^a ≤ L^e := by
  calc _ ≤ L*L^a := by gcongr
       _ = L^(a+1) := by rw [rpow_add (zero_lt_one.trans_le hl),rpow_one,mul_comm]
       _ ≤ _ := by rw [← rpow_natCast]; exact rpow_le_rpow_of_exponent_le hl he

end
end Erdos970.Research.Short127
