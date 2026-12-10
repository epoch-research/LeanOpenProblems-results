import Submission.E138.EllipticBasic

/-! Algebraic ellipticity at a single point. Distribute `H * lin` symmetrically
among the entries of the double sum. For `i < j` the `w j ^ 2` error cancels
exactly; what is left is small relative to the weighted energy. -/
namespace E138.Elliptic
noncomputable section
open scoped BigOperators
variable {m : ℕ}

private theorem energy_nonneg (w : Vect m) : 0 ≤ energy w :=
  Finset.sum_nonneg fun i _ => mul_nonneg (d_pos i).le (sq_nonneg _)

private theorem term_le_energy (w : Vect m) (i : Fin m) : d i * w i^2 ≤ energy w :=
  Finset.single_le_sum (fun j _ => mul_nonneg (d_pos j).le (sq_nonneg (w j))) (Finset.mem_univ i)

theorem norm_energy (w : Vect m) : floorWeight m * ‖w‖^2 ≤ energy w := by
  have hn : ‖w‖ ≤ Real.sqrt (∑ i, w i^2) := by
    apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2
    intro i
    apply Real.le_sqrt_of_sq_le
    rw [Real.norm_eq_abs, sq_abs]
    exact Finset.single_le_sum (fun j _ => sq_nonneg (w j)) (Finset.mem_univ i)
  have hn2 := pow_le_pow_left₀ (norm_nonneg w) hn 2
  rw [Real.sq_sqrt (Finset.sum_nonneg (fun i _ => sq_nonneg (w i)))] at hn2
  calc
    _ ≤ floorWeight m * ∑ i, w i^2 := mul_le_mul_of_nonneg_left hn2 (floorWeight_pos m).le
    _ = ∑ i, floorWeight m * w i^2 := Finset.mul_sum ..
    _ ≤ energy w := by
      apply Finset.sum_le_sum; intro i _
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      exact pow_le_pow_left₀ (pow_nonneg (ratio_pos m).le _) (pow_le_pow_of_le_one
        (ratio_pos m).le (ratio_le_one m) i.isLt.le) 4

private def cell (s c w : Vect m) (i j : Fin m) := raw s c w i j +
    (a i * (s i * w i^2)) * (b j * s j) + (b i * s i) * (a j * (s j * w j^2))

private theorem sum_cell (x w : Vect m) :
    (∑ i, ∑ j, cell (S x) (C x) w i j) = curve (S x) (C x) w (H x) := by
  simp only [cell, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, curve, H, lin]
  ring

private theorem cell_comm (s c w : Vect m) (i j : Fin m) : cell s c w i j = cell s c w j i := by
  have ha : coeff i j = coeff j i := by
    rcases lt_trichotomy i j with h | rfl | h
    · simp [coeff, h, h.ne, h.ne', not_lt_of_ge h.le]
    · rfl
    · simp [coeff, h, h.ne, h.ne', not_lt_of_ge h.le]
  unfold cell raw; rw [ha]; ring

private theorem cell_diag (x w : Vect m) (i : Fin m) :
    cell (S x) (C x) w i i = d i * w i^2 := by
  simp only [cell, raw, coeff, ite_true, a, d, S, C]
  linear_combination (b i)^4 * (w i)^2 * Real.sin_sq_add_cos_sq (freq * x i)

private theorem unit_factors (z x y : ℝ) (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    |z * (x * y)| ≤ |z| := by
  simp only [abs_mul]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left (mul_le_mul hx hy (abs_nonneg _) zero_le_one) (abs_nonneg z)

/-- The earlier/later mixed weight, compared to the geometric mean of the two
energy weights. The strict index gap saves a factor of `ratio m`. -/
private theorem gap {i j : Fin m} (hij : i < j) : b j ≤ ratio m * b i := by
  calc
    _ ≤ (ratio m)^(i.val+1) := pow_le_pow_of_le_one (ratio_pos m).le (ratio_le_one m) hij
    _ = _ := pow_succ' ..

private theorem mixed_bound (w : Vect m) {i j : Fin m} (hij : i < j) :
    |2 * (b i * a j) * (w i * w j)| ≤ 2 * ratio m * energy w := by
  have hweight : b i * a j ≤ ratio m * (b i^2 * b j^2) := calc
    _ = (b i * b j^2) * b j := by unfold a; ring
    _ ≤ (b i * b j^2) * (ratio m * b i) := mul_le_mul_of_nonneg_left (gap hij)
      (mul_nonneg (b_pos i).le (sq_nonneg _))
    _ = _ := by ring
  calc
    _ = (b i * a j) * (2 * |w i| * |w j|) := by
      simp only [abs_mul, abs_of_pos (b_pos i), abs_of_pos (a_pos j), abs_of_pos (by norm_num : (0:ℝ) < 2)]; ring
    _ ≤ (ratio m * (b i^2 * b j^2)) * (2 * |w i| * |w j|) :=
      mul_le_mul_of_nonneg_right hweight (by positivity)
    _ = ratio m * (2 * (b i^2 * |w i|) * (b j^2 * |w j|)) := by ring
    _ ≤ ratio m * ((b i^2 * |w i|)^2 + (b j^2 * |w j|)^2) := by
      apply mul_le_mul_of_nonneg_left _ (ratio_pos m).le
      nlinarith only [sq_nonneg (b i^2 * |w i| - b j^2 * |w j|)]
    _ = ratio m * (d i * w i^2 + d j * w j^2) := by simp only [mul_pow, sq_abs, d]; ring
    _ ≤ ratio m * (energy w + energy w) := mul_le_mul_of_nonneg_left
      (add_le_add (term_le_energy w i) (term_le_energy w j)) (ratio_pos m).le
    _ = _ := by ring

private theorem diag_error_bound (w : Vect m) {i j : Fin m} (hij : i < j) :
    |(a i * b j - b i * a j) * w i^2| ≤ ratio m * energy w := by
  have hmono : b j ≤ b i := pow_le_pow_of_le_one (ratio_pos m).le (ratio_le_one m) hij.le
  have hpos : 0 ≤ a i * b j - b i * a j := calc
    0 ≤ (b i * b j) * (b i^2 - b j^2) := mul_nonneg (mul_nonneg (b_pos i).le (b_pos j).le)
      (sub_nonneg.mpr (pow_le_pow_left₀ (b_pos j).le hmono _))
    _ = _ := by unfold a; ring
  rw [abs_of_nonneg (mul_nonneg hpos (sq_nonneg _))]
  have hd : a i * b j - b i * a j ≤ ratio m * d i := calc
    _ ≤ a i * b j := sub_le_self _ (mul_nonneg (b_pos i).le (a_pos j).le)
    _ ≤ a i * (ratio m * b i) := mul_le_mul_of_nonneg_left (gap hij) (a_pos i).le
    _ = _ := by unfold a d; ring
  calc
    _ ≤ (ratio m * d i) * w i^2 := mul_le_mul_of_nonneg_right hd (sq_nonneg _)
    _ = ratio m * (d i * w i^2) := mul_assoc ..
    _ ≤ _ := mul_le_mul_of_nonneg_left (term_le_energy w i) (ratio_pos m).le

private theorem ordered_lower (x w : Vect m) {i j : Fin m} (hij : i < j) :
    -(3 * ratio m * energy w) ≤ cell (S x) (C x) w i j := by
  have mix := (unit_factors (2 * (b i * a j) * (w i * w j)) (C x i) (C x j)
    (Real.abs_cos_le_one _) (Real.abs_cos_le_one _)).trans (mixed_bound w hij)
  have err := (unit_factors ((a i * b j - b i * a j) * w i^2) (S x i) (S x j)
    (Real.abs_sin_le_one _) (Real.abs_sin_le_one _)).trans (diag_error_bound w hij)
  have hcell : cell (S x) (C x) w i j =
      (2 * (b i * a j) * (w i * w j)) * (C x i * C x j) +
        ((a i * b j - b i * a j) * w i^2) * (S x i * S x j) := by
    simp only [cell, raw, coeff, if_neg hij.ne, if_pos hij]; ring
  rw [hcell]
  linarith only [(abs_le.mp mix).1, (abs_le.mp err).1]

theorem curve_center (x w : Vect m) : energy w / 2 ≤ curve (S x) (C x) w (H x) := by
  have pt (i j : Fin m) : (if i = j then d i * w i^2 else 0) - 3 * ratio m * energy w ≤
      cell (S x) (C x) w i j := by
    rcases lt_trichotomy i j with h | rfl | h
    · simpa only [if_neg h.ne, zero_sub] using ordered_lower x w h
    · rw [if_pos rfl, cell_diag]
      exact sub_le_self _ (mul_nonneg (mul_nonneg (by norm_num) (ratio_pos m).le) (energy_nonneg _))
    · rw [cell_comm]; simpa only [if_neg h.ne', zero_sub] using ordered_lower x w h
  have total := calc
    energy w - (m:ℝ) * ((m:ℝ) * (3 * ratio m * energy w)) =
        ∑ i, ∑ j, ((if i = j then d i * w i^2 else 0) - 3 * ratio m * energy w) := by
      simp [Finset.sum_sub_distrib, energy, nsmul_eq_mul]
    _ ≤ ∑ i, ∑ j, cell (S x) (C x) w i j := Finset.sum_le_sum fun i _ =>
      Finset.sum_le_sum fun j _ => pt i j
    _ = _ := sum_cell x w
  have small : (m:ℝ) * m * (3 * ratio m) ≤ 1 / 2 := by
    unfold ratio
    field_simp
    nlinarith [sq_nonneg (m:ℝ), Nat.cast_nonneg (α := ℝ) m]
  linarith only [total, mul_le_mul_of_nonneg_right small (energy_nonneg w)]

end
end E138.Elliptic
