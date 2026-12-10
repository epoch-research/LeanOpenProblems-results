import Submission.HierarchyParams

/-! # Consequences of the numerical hierarchy bounds -/
namespace EG.Hierarchy
noncomputable section

def zBudget (n : ℕ) (L : ℝ) (j : ℕ) : ℝ := ((j:ℝ)+1)*(kappa L+beta L)*n
def qBudget (n : ℕ) (L : ℝ) (j : ℕ) : ℝ := ((j:ℝ)+1)*scale L j*n

lemma scale_mono (L : ℝ) : Monotone (scale L) := by
  apply monotone_nat_of_le_succ; intro k; change scale L k ≤ (scale L k)^20
  exact Nat.le_self_pow (by decide) _

lemma scale_lo {L : ℝ} (j : ℕ) : L^3000 ≤ (scale L j : ℝ) :=
  (Nat.le_ceil _).trans (Nat.cast_le.mpr (scale_mono L (Nat.zero_le j)))

lemma scale_one {L : ℝ} (hL : 1 ≤ L) (j : ℕ) : (1:ℝ) ≤ scale L j := (one_le_pow₀ hL).trans (scale_lo _)

lemma eta_pos : 0 < eta := by norm_num [eta]
lemma eta_le_one : eta ≤ 1 := by norm_num [eta]
lemma beta_nn (L : ℝ) : 0 ≤ beta L := by unfold beta; positivity
lemma kappa_nn (L : ℝ) : 0 ≤ kappa L := by unfold kappa; positivity
lemma beta_le_one {L : ℝ} (hL : 1 ≤ L) : beta L ≤ 1 := by
  simpa only [beta, div_one] using one_div_le_one_div_of_le zero_lt_one (one_le_pow₀ (n := 40) hL)

lemma loss_nn (n : ℕ) (L : ℝ) (J : ℕ) : 0 ≤ loss n L J := by
  unfold loss cutoff; have := kappa_nn L; have := beta_nn L; positivity

lemma zBudget_le {n J j : ℕ} {L : ℝ} (b : Bounds n L J) (hj : j ≤ J) : zBudget n L j ≤ cutoff n L := by
  apply le_trans _ b.exceptions
  unfold zBudget; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (add_le_add_left (Nat.cast_le.mpr hj) _) (add_nonneg (kappa_nn _) (beta_nn _))) (Nat.cast_nonneg _)

lemma qBudget_le {n J j : ℕ} {L h : ℝ} (b : Bounds n L J) (hj : j ≤ J) (hh : cutoff n L ≤ h) :
    qBudget n L j ≤ degreeCap L (scale L j)*(beta L/3)*h := by
  have hL : 1 ≤ L := by linarith only [b.log_ge]
  have hs := scale_one hL j
  have hβ := beta_nn L
  have ha : 0 ≤ cutoff n L := by unfold cutoff; positivity
  have hlev : (j:ℝ)+1 ≤ (J:ℝ)+1 := by exact_mod_cast Nat.succ_le_succ hj
  have h₁ := mul_le_mul_of_nonneg_right hlev (Nat.cast_nonneg n)
  have h₂ := mul_le_mul_of_nonneg_left b.crossing (Nat.cast_nonneg (scale L j))
  have h₃ := mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (scale L j))
  calc qBudget n L j ≤ ((scale L j:ℝ)*L^80)*(beta L/3)*cutoff n L := by unfold qBudget; linarith only [h₂,h₃]
       _ ≤ _ := by
         exact mul_le_mul (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity)) hh ha (by positivity)

lemma degree_bounds {n J : ℕ} {L : ℝ} (b : Bounds n L J) (j : ℕ) :
    0 < listCap L ∧ 0 < degreeCap L (scale L j) ∧ 6*(listSize L:ℝ) ≤ beta L * degreeCap L (scale L j) := by
  have hL : 0 < L := by linarith only [b.log_ge]
  have hs := scale_one (show 1 ≤ L by linarith only [b.log_ge]) j
  have hD : L^80 ≤ (degreeCap L (scale L j):ℝ) :=
    (le_mul_of_one_le_left (by positivity) hs).trans (Nat.le_ceil _)
  exact ⟨Nat.ceil_pos.mpr (pow_pos hL _), Nat.cast_pos.mp ((pow_pos hL 80).trans_le hD),
    b.unlisted.trans (mul_le_mul_of_nonneg_left hD (beta_nn L))⟩

end
end EG.Hierarchy
