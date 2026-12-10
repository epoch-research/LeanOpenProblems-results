import Submission.PaletteCayley
/-! Uniform norm estimate for the normalized orbit-break polynomial. -/
open scoped BigOperators
namespace Erdos97Palette
lemma normSq_prod_three_lip (a b : Fin 3 → ℂ) (z : ℂ) (e : ℝ) (_he : 0 ≤ e) (he' : e ≤ 1)
    (hz : ‖z‖ = 1) (hb : ∀ i, ‖b i‖ ≤ 3) (hd : ∀ i, ‖a i - b i‖ ≤ e) :
    |(∏ i, Complex.normSq (z - a i)) - ∏ i, Complex.normSq (z - b i)| ≤ 16875 * e := by
  let A : Fin 3 → ℝ := fun i ↦ Complex.normSq (z - a i)
  let B : Fin 3 → ℝ := fun i ↦ Complex.normSq (z - b i)
  have h : ∀ i : Fin 3, |A i| ≤ 25 ∧ |B i| ≤ 25 ∧ |A i - B i| ≤ 9 * e := by
    intro i
    have hzb : ‖z - b i‖ ≤ 4 := by linarith [norm_sub_le z (b i), hb i]
    have hh : |‖z - a i‖ - ‖z - b i‖| ≤ e := by
      have ht := abs_norm_sub_norm_le (z - a i) (z - b i)
      rw [show z - a i - (z - b i) = b i - a i by abel, norm_sub_rev (b i) (a i)] at ht
      exact ht.trans (hd i)
    have hza : ‖z - a i‖ ≤ 5 := by linarith [(abs_le.mp hh).2]
    dsimp only [A, B]
    rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, abs_of_nonneg (sq_nonneg _), abs_of_nonneg (sq_nonneg _), sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    refine ⟨?_, ?_, ?_⟩
    · nlinarith [sq_le_sq₀ (norm_nonneg (z - a i)) (by norm_num : (0:ℝ) ≤ 5) |>.mpr hza]
    · nlinarith [sq_le_sq₀ (norm_nonneg (z - b i)) (by norm_num : (0:ℝ) ≤ 4) |>.mpr hzb]
    · exact mul_le_mul (show ‖z - a i‖ + ‖z - b i‖ ≤ 9 by linarith) hh (abs_nonneg _) (by norm_num)
  change |(∏ i, A i) - ∏ i, B i| ≤ _
  rw [Fin.prod_univ_three, Fin.prod_univ_three]
  have bound (x y d : ℝ) (hx : |x| ≤ 25) (hy : |y| ≤ 25) (hd : |d| ≤ 9 * e) :
      |x*y*d| ≤ 5625*e := by
    rw [abs_mul, abs_mul]
    calc
      _ ≤ (25*25)*(9*e) := mul_le_mul (mul_le_mul hx hy (abs_nonneg _) (by norm_num)) hd (abs_nonneg _) (by norm_num)
      _ = _ := by ring
  set x := B 1 * B 2 * (A 0 - B 0)
  set y := A 0 * B 2 * (A 1 - B 1)
  set d := A 0 * A 1 * (A 2 - B 2)
  have hx : |x| ≤ 5625*e := bound _ _ _ (h 1).2.1 (h 2).2.1 (h 0).2.2
  have hy : |y| ≤ 5625*e := bound _ _ _ (h 0).1 (h 2).2.1 (h 1).2.2
  have hq : |d| ≤ 5625*e := bound _ _ _ (h 0).1 (h 1).1 (h 2).2.2
  rw [show A 0*A 1*A 2-B 0*B 1*B 2 = x+y+d by dsimp [x,y,d]; ring]
  linarith [abs_add_le (x+y) d, abs_add_le x y]
end Erdos97Palette
