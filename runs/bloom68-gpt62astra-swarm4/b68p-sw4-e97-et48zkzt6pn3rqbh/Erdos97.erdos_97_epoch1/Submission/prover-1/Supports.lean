import Submission.SupportBox
import Submission.SupportData

/-!
# Strict supports on the enclosed configuration

We compare real sites to the integer grid certified in `SupportData`.
A displacement of at most one grid unit in each coordinate changes the
score for a normal `(a,b)` by at most `|a| + |b|`.
-/

namespace E97Witness

open SupportCert

/-- First coordinate of the integer normal exposing site `i`. -/
noncomputable def bx (i : Fin 145) : ℝ := (normal i).1

/-- Second coordinate of the integer normal exposing site `i`. -/
noncomputable def byy (i : Fin 145) : ℝ := (normal i).2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem site_grid_tests : ∀ i : Fin 145,
    (boxSite i).1.GridTest scale (grid i).1 ∧ (boxSite i).2.GridTest scale (grid i).2 := by
  decide +kernel

private theorem score_error (z : Vec) (hz : Enclosed z) (i j : Fin 145) :
    |(scale : ℝ) * (bx i * wx z j + byy i * wy z j) - (score (normal i) (grid j) : ℝ)| ≤
      (allowance (normal i) : ℝ) := by
  obtain ⟨hx, hy⟩ := fits_site z hz j
  obtain ⟨tx, ty⟩ := site_grid_tests j
  have h₁ := mul_le_mul_of_nonneg_left (hx.grid tx) (abs_nonneg (bx i))
  have h₂ := mul_le_mul_of_nonneg_left (hy.grid ty) (abs_nonneg (byy i))
  calc
    _ = |bx i * ((scale : ℝ) * wx z j - (grid j).1) +
        byy i * ((scale : ℝ) * wy z j - (grid j).2)| := by
      simp only [bx, byy, score, Int.cast_mul, Int.cast_add]
      congr 1
      ring
    _ ≤ _ := abs_add_le _ _
    _ ≤ _ := by
      simpa only [abs_mul, mul_one, bx, byy, allowance, Int.cast_abs, Int.cast_add] using
        add_le_add h₁ h₂

/-- Each site uniquely maximizes its integer linear form, uniformly throughout `Enclosed`. -/
theorem supports (z : Vec) (hz : Enclosed z) (i j : Fin 145) (hne : j ≠ i) :
    bx i * wx z j + byy i * wy z j < bx i * wx z i + byy i * wy z i := by
  have hsep : (score (normal i) (grid j) : ℝ) + 2 * (allowance (normal i) : ℝ) <
      (score (normal i) (grid i) : ℝ) := by exact_mod_cast separated i j hne
  have hj := (abs_le.mp (score_error z hz i j)).2
  have hi := (abs_le.mp (score_error z hz i i)).1
  refine lt_of_mul_lt_mul_left (a := (scale : ℝ)) ?_ (by norm_num [scale])
  linarith only [hj, hi, hsep]

end E97Witness
