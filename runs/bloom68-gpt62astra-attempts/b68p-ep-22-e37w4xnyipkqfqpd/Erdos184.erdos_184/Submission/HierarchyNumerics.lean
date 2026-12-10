import Submission.HierarchyScales
import Submission.HierarchyLimits

/-! # Discharging the hierarchy bounds at all sufficiently large orders -/
namespace EG.Hierarchy
noncomputable section
open Filter

private theorem log_work {n : ℕ} (hn : 2 ≤ n) : (Nat.log 2 n:ℝ) ≤ 2*logOrder n := by
  have hn₀ : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hL₀ : 0 ≤ logOrder n := Real.log_nonneg (by linarith only [show (2:ℝ) ≤ n by exact_mod_cast hn])
  have h : Real.log n ≤ logOrder n := Real.log_le_log hn₀ (by linarith only [hn₀])
  have hh : (1:ℝ)/2 ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
  apply (Real.natLog_le_logb n 2).trans
  simp only [Real.logb,Nat.cast_ofNat]
  apply (div_le_iff₀ (by linarith only [hh])).mpr
  linarith only [h,mul_le_mul_of_nonneg_left hh hL₀]

private theorem top_le_cutoff {n : ℕ} {L : ℝ} (hn : 1 ≤ n) (hL : 0 < L) (h24 : L^24 ≤ n) :
    (n:ℝ)^(1/10:ℝ) ≤ cutoff n L := by
  have hsqrt : L^12 ≤ Real.sqrt n := Real.le_sqrt_of_sq_le (by simpa only [← pow_mul] using h24)
  have hroot : (n:ℝ)^(1/10:ℝ) ≤ Real.sqrt n := by
    rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by norm_num)
  apply (le_div_iff₀ (pow_pos hL _)).mpr
  exact (mul_le_mul hroot hsqrt (by positivity) (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt (Nat.cast_nonneg n))

/-- An elementary finite check after the two little-o estimates. -/
theorem bounds_of_log_room {n : ℕ} {L : ℝ} (hLn : L = logOrder n) (hn : 2 ≤ n) (h100 : 100 ≤ L)
    (h24 : L^24 ≤ n) (htiny : (10:ℝ)^14*(Real.log L)^2 ≤ L) : Bounds n L (levels L) := by
  have hL : 2 ≤ L := by linarith
  have hL₁ : 1 ≤ L := by linarith
  have hL₀ : 0 < L := by linarith
  have hnn : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
  have ha : 0 ≤ cutoff n L := div_nonneg hnn (pow_nonneg hL₀.le _)
  have inv_anti {i j : ℕ} (hij : i ≤ j) : 1/L^j ≤ 1/L^i :=
    one_div_le_one_div_of_le (pow_pos hL₀ _) (pow_le_pow_right₀ hL₁ hij)
  obtain ⟨hJ,_,hη⟩ := levels_estimates hL
  have htop := scale_top hn hL hLn htiny
  have hs := htop.trans (top_le_cutoff (by omega) hL₀ h24)
  have hlog := log_work hn; rw [← hLn] at hlog
  have ht : (listSize L:ℝ) ≤ 2*L^3 := by
    calc (⌈L^3⌉₊:ℝ) ≤ L^3+1 := (Nat.ceil_lt_add_one (by positivity)).le
         _ ≤ _ := by linarith only [one_le_pow₀ (n := 3) hL₁]
  have hb : beta L ≤ 1/L^12 := inv_anti (by decide)
  have hk : kappa L ≤ beta L := inv_anti (by decide)
  have hβ' : n*beta L ≤ cutoff n L := by simpa only [cutoff,div_eq_mul_inv,one_mul] using mul_le_mul_of_nonneg_left hb hnn
  have hκ' : n*kappa L ≤ cutoff n L := (mul_le_mul_of_nonneg_left hk hnn).trans hβ'
  have hLoss : loss n L (levels L) ≤ 11*L*cutoff n L := by
    have hfac : 2*(n:ℝ)*kappa L + 2*scale L (levels L) ≤ 4*cutoff n L := by linarith only [hs,hκ']
    have hprod := mul_le_mul hfac hlog (Nat.cast_nonneg _) (by positivity)
    unfold loss; linarith only [hprod, hβ', le_mul_of_one_le_left ha hL₁]
  refine ⟨hL,htop,?_,?_,?_,?_,?_⟩
  · have hsum : kappa L + beta L ≤ 2*beta L := by linarith only [hk]
    have h₁ : (2*L)*(2*beta L) ≤ 1/L^12 := by
      calc (2*L)*(2*beta L) = (4*L)/L^40 := by unfold beta; ring
           _ ≤ _ := (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by
             rw [show 4*L*L^12 = 4*L^13 by ring,one_mul]
             exact coeff_pow_le hL₁ (by linarith) (by decide))
    have h₂ := (mul_le_mul hJ hsum (add_nonneg (kappa_nn _) (beta_nn _)) (by positivity)).trans h₁
    exact (mul_le_mul_of_nonneg_right h₂ hnn).trans_eq (by unfold cutoff; ring)
  · calc 6*(listSize L:ℝ) ≤ 12*L^3 := by linarith only [ht]
         _ ≤ L^60*beta L := by
           rw [beta, mul_one_div]; apply (le_div_iff₀ (by positivity)).mpr
           rw [show 12*L^3*L^40 = 12*L^43 by ring]; exact coeff_pow_le hL₁ (by linarith) (by decide)
         _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.le_ceil _) (beta_nn _)
  · have h₁ : 3*((levels L:ℝ)+1) ≤ L^28 :=
      (show 3*((levels L:ℝ)+1) ≤ 6*L^1 by linarith only [hJ]).trans
        (coeff_pow_le hL₁ (by linarith) (by decide))
    exact (mul_le_mul_of_nonneg_right h₁ hnn).trans_eq (by unfold cutoff beta; field_simp)
  · calc 6*(listSize L:ℝ) ≤ 12*L^3 := by linarith only [ht]
         _ ≤ L^40 := coeff_pow_le hL₁ (by linarith) (by decide)
         _ = _ := by unfold beta; field_simp
  · calc ((levels L:ℝ)+1)*loss n L (levels L) + n*eta^levels L ≤
             (2*L)*(11*L*cutoff n L) + n*(1/L^10) := add_le_add
                (mul_le_mul hJ hLoss (loss_nn ..) (by positivity)) (mul_le_mul_of_nonneg_left hη hnn)
         _ = (n:ℝ)*(23/L^10) := by unfold cutoff; field_simp; ring
         _ ≤ (n:ℝ)*(1/L^6) := by
           apply mul_le_mul_of_nonneg_left _ hnn
           apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
           simpa only [one_mul] using coeff_pow_le hL₁ (show 23 ≤ L by linarith) (show 6 < 10 by decide)
         _ = _ := by ring

/-- One absolute scale schedule works at every sufficiently large order. -/
theorem eventually_bounds : ∀ᶠ n : ℕ in atTop, Bounds n (logOrder n) (levels (logOrder n)) :=
  eventually_log_room.mono fun _ h => bounds_of_log_room rfl h.1 h.2.1 h.2.2.1 h.2.2.2

end
end EG.Hierarchy
