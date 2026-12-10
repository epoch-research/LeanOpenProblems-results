import Submission.KG3SpectralSpaces

/-! # The numerical envelope of the Johnson eigenvalues at `n = 3*r+1` -/
namespace K3Flags.Johnson
noncomputable section
variable {t n r j i : ℕ}

lemma ratio_antitone_step (hj : j < r) (hr : r ≤ t) : ratio t r (j+1) ≤ ratio t r j := by
  rw [ratio_succ hj hr]
  apply (div_le_iff₀ (by exact_mod_cast (show 0 < t-j by omega))).mpr
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast (show r-j ≤ t-j by omega)) (ratio_nonneg _ _ _)

lemma ratio_antitone (hij : i ≤ j) (hj : j ≤ r) (hr : r ≤ t) : ratio t r j ≤ ratio t r i := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hij ih => exact (ratio_antitone_step (by omega) hr).trans (ih (by omega))

lemma ratio_two (hr : 2 ≤ r) (hn : r ≤ n) :
    ratio n r 2 = ((r:ℝ)/n) * (r-1:ℝ) / (n-1:ℝ) := by
  rw [ratio_succ (j := 1) (by omega) hn, ratio_one (by omega) hn,
    Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]

lemma ratio_diff (hr : 2 ≤ r) (hn : r ≤ n) : ratio n r 1 - ratio n r 2 = rho n r := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hr.trans hn
  rw [ratio_one (by omega) hn, ratio_two hr hn, rho]
  field_simp [show (n:ℝ) - 1 ≠ 0 by linarith, show (n:ℝ) ≠ 0 by linarith]
  ring

lemma exterior_size (r : ℕ) : 3*r+1-r = 2*r+1 := by omega

lemma exterior_one (hr : 1 ≤ r) : ratio (2*r+1) r 1 = p r := by
  rw [ratio_one (by omega) (by omega), p]
  push_cast
  rfl

lemma exterior_two (hr : 2 ≤ r) : ratio (2*r+1) r 2 = l r := by
  rw [ratio_two hr (by omega), l]
  push_cast
  have hp : (0:ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  field_simp
  ring

lemma exterior_three (hr : 3 ≤ r) : ratio (2*r+1) r 3 = b r := by
  rw [ratio_succ (j := 2) (by omega) (by omega), exterior_two (by omega),
    Nat.cast_sub (by omega : 2 ≤ r), Nat.cast_sub (by omega : 2 ≤ 2*r+1), l, b]
  push_cast
  have hr' : (3:ℝ) ≤ r := by exact_mod_cast hr
  field_simp
  ring

lemma eigen_one (hr : 1 ≤ r) : eigen (3*r+1) r 1 = -p r := by
  simp [eigen, exterior_size, exterior_one hr]

/-- All layers from degree two onwards lie between `-b r` and `l r`. -/
lemma eigen_bounds (hr : 2 ≤ r) (hj : 2 ≤ j) (hjr : j ≤ r) :
    -b r ≤ eigen (3*r+1) r j ∧ eigen (3*r+1) r j ≤ l r := by
  have hr' : (2:ℝ) ≤ r := by exact_mod_cast hr
  have hb : 0 ≤ b r := by
    unfold b
    apply div_nonneg (mul_nonneg (by linarith) (by linarith))
    exact mul_nonneg (by positivity) (by linarith)
  have hl : 0 ≤ l r := exterior_two hr ▸ ratio_nonneg _ _ _
  rw [eigen, exterior_size]
  by_cases h : j = 2
  · subst j
    norm_num [exterior_two hr]
    linarith
  · have h3 : 3 ≤ j := by omega
    have hU := ratio_antitone hj hjr (show r ≤ 2*r+1 by omega)
    have hL := ratio_antitone h3 hjr (show r ≤ 2*r+1 by omega)
    rw [exterior_two hr] at hU
    rw [exterior_three (by omega)] at hL
    have hq := ratio_nonneg (2*r+1) r j
    rcases neg_one_pow_eq_or ℝ j with h | h <;> rw [h] <;> constructor <;> linarith

end
end K3Flags.Johnson
