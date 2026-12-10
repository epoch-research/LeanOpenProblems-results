import Mathlib

/-!
# Scalar calibration for the three tail prices

At scale `Z`, the small-cutoff term costs `1 / Z^4`, the square-root term
costs `1 / Z`, and the large-cutoff term costs at most `2 / Z^4`. The spare
factor `P^3` absorbs the sum of their coefficients before taking a fourth root.
-/

namespace E773.TailScale5

/-- Common base scale for exponent loss `k` and desired saving `p`. -/
def Z (P k p : ℕ) : ℕ := P ^ (k + 4 * p + 3)

/-- Lower gcd cutoff. -/
def D (P k p : ℕ) : ℕ := (Z P k p) ^ 2

/-- Upper gcd cutoff. -/
def G (P k p : ℕ) : ℕ := (Z P k p) ^ 20

/-- Fourier threshold. -/
noncomputable def threshold (P k p : ℕ) : ℝ := 1 / (Z P k p : ℝ) ^ 4

/-- Minimum admissible height for the calibrated cutoffs. -/
def height (P k p : ℕ) : ℕ := (G P k p) ^ 2

/-- The scalar part of the four-tail estimate. -/
noncomputable def price (D G Y : ℕ) (s : ℝ) : ℝ :=
  (D : ℝ) ^ 6 * s ^ 4 + 1 / Real.sqrt (D : ℝ) + (1 / (G : ℝ) + 1 / (Y : ℝ)) / s ^ 4

theorem D_eq (P k p : ℕ) : D P k p = P ^ (2 * (k + 4 * p + 3)) := by
  rw [D, Z, Nat.mul_comm 2 (k + 4 * p + 3), pow_mul]

theorem G_eq (P k p : ℕ) : G P k p = P ^ (20 * (k + 4 * p + 3)) := by
  rw [G, Z, Nat.mul_comm 20 (k + 4 * p + 3), pow_mul]

theorem height_eq (P k p : ℕ) : height P k p = P ^ (40 * (k + 4 * p + 3)) := by
  rw [height, G_eq, ← pow_mul]
  congr 1
  ring

theorem threshold_eq (P k p : ℕ) :
    threshold P k p = 1 / (P : ℝ) ^ (4 * (k + 4 * p + 3)) := by
  rw [threshold, Z, Nat.cast_pow, Nat.mul_comm 4 (k + 4 * p + 3), pow_mul]

theorem Z_pos {P k p : ℕ} (hP : 2 ≤ P) : 0 < Z P k p :=
  pow_pos (by omega : 0 < P) _

theorem D_pos {P k p : ℕ} (hP : 2 ≤ P) : 0 < D P k p := pow_pos (Z_pos hP) 2

theorem D_le_G {P k p : ℕ} (hP : 2 ≤ P) : D P k p ≤ G P k p :=
  Nat.pow_le_pow_right (Z_pos hP) (by decide : 2 ≤ 20)

theorem D_bounds {P k p : ℕ} (hP : 2 ≤ P) : 0 < D P k p ∧ D P k p ≤ G P k p :=
  ⟨D_pos hP, D_le_G hP⟩

theorem G_pos {P k p : ℕ} (hP : 2 ≤ P) : 0 < G P k p := pow_pos (Z_pos hP) 20

theorem height_pos {P k p : ℕ} (hP : 2 ≤ P) : 0 < height P k p := pow_pos (G_pos hP) 2

theorem G_le_height (P k p : ℕ) : G P k p ≤ height P k p := Nat.le_pow (by decide : 0 < 2)

theorem threshold_pos {P k p : ℕ} (hP : 2 ≤ P) : 0 < threshold P k p := by
  have hz : 0 < (Z P k p : ℝ) := by exact_mod_cast Z_pos (k := k) (p := p) hP
  exact one_div_pos.mpr (pow_pos hz 4)

theorem threshold_le_one {P k p : ℕ} (hP : 2 ≤ P) : threshold P k p ≤ 1 := by
  have hz : 1 ≤ (Z P k p : ℝ) := by exact_mod_cast (show 1 ≤ Z P k p from Z_pos hP)
  exact (div_le_one (pow_pos (zero_lt_one.trans_le hz) 4)).2 (one_le_pow₀ hz)

theorem threshold_bounds {P k p : ℕ} (hP : 2 ≤ P) :
    0 < threshold P k p ∧ threshold P k p ≤ 1 := ⟨threshold_pos hP, threshold_le_one hP⟩

theorem pow_mul_threshold_eq_one {P k p : ℕ} (hP : 2 ≤ P) :
    (P : ℝ) ^ (4 * (k + 4 * p + 3)) * threshold P k p = 1 := by
  rw [threshold_eq, ← mul_div_assoc, mul_one, div_self]
  exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (by omega))

/-- Once the height condition holds, the total scalar price costs at most `4 / Z`. -/
theorem price_le_four_div_Z {P k p Y : ℕ} (hP : 2 ≤ P) (hY : height P k p ≤ Y) :
    price (D P k p) (G P k p) Y (threshold P k p) ≤ 4 / (Z P k p : ℝ) := by
  let z : ℝ := Z P k p
  have hz1 : 1 ≤ z := by
    dsimp only [z]
    exact_mod_cast (show 1 ≤ Z P k p from Z_pos hP)
  have hz : 0 < z := zero_lt_one.trans_le hz1
  have hGY : z ^ 20 ≤ (Y : ℝ) := by
    change (Z P k p : ℝ) ^ 20 ≤ (Y : ℝ)
    exact_mod_cast (G_le_height P k p).trans hY
  have hyInv := one_div_le_one_div_of_le (pow_pos hz 20) hGY
  have h14 : 1 / z ^ 4 ≤ 1 / z := one_div_le_one_div_of_le hz <|
    (pow_one z).symm.le.trans (pow_le_pow_right₀ hz1 (by decide : 1 ≤ 4))
  simp only [price, D, G, threshold, Nat.cast_pow]
  change (z ^ 2) ^ 6 * (1 / z ^ 4) ^ 4 + 1 / Real.sqrt (z ^ 2) +
    (1 / z ^ 20 + 1 / (Y : ℝ)) / (1 / z ^ 4) ^ 4 ≤ 4 / z
  rw [Real.sqrt_sq hz.le]
  calc
    _ ≤ (z ^ 2) ^ 6 * (1 / z ^ 4) ^ 4 + 1 / z +
          (1 / z ^ 20 + 1 / z ^ 20) / (1 / z ^ 4) ^ 4 :=
      add_le_add_right (div_le_div_of_nonneg_right (add_le_add_right hyInv _) (by positivity)) _
    _ = 3 * (1 / z ^ 4) + 1 / z := by field_simp [hz.ne']; ring
    _ ≤ 4 * (1 / z) := by linarith only [h14]
    _ = 4 / z := mul_one_div _ _

private theorem eight_le_cube {P : ℕ} (hP : 2 ≤ P) : (8 : ℝ) ≤ (P : ℝ) ^ 3 := by
  exact_mod_cast (show 8 ≤ P ^ 3 from Nat.pow_le_pow_left hP 3)

/-- Calibrated saving before restoring the fourth power of the norm scale. -/
theorem calibrated_price_le {P k p Y : ℕ} (hP : 2 ≤ P) (hY : height P k p ≤ Y) :
    (P : ℝ) ^ k * price (D P k p) (G P k p) Y (threshold P k p) ≤
      1 / ((P : ℝ) ^ p) ^ 4 := by
  have hP₀ : 0 < (P : ℝ) := by exact_mod_cast (show 0 < P by omega)
  have hbudget : (4 : ℝ) ≤ (P : ℝ) ^ 3 := (by norm_num : (4 : ℝ) ≤ 8).trans (eight_le_cube hP)
  have hZ : (Z P k p : ℝ) = (P : ℝ) ^ k * ((P : ℝ) ^ p) ^ 4 * (P : ℝ) ^ 3 := by
    rw [Z, Nat.cast_pow, pow_add, pow_add, Nat.mul_comm 4 p, pow_mul]
  calc
    _ ≤ (P : ℝ) ^ k * (4 / (Z P k p : ℝ)) :=
      mul_le_mul_of_nonneg_left (price_le_four_div_Z hP hY) (by positivity)
    _ = (4 / (P : ℝ) ^ 3) / ((P : ℝ) ^ p) ^ 4 := by rw [hZ]; field_simp
    _ ≤ _ := div_le_div_of_nonneg_right ((div_le_one (pow_pos hP₀ 3)).2 hbudget) (by positivity)

/-- Convert the calibrated fourth moment into the requested linear saving. `A`
need not be nonnegative. -/
theorem fourth_of_calibration {P k p Y : ℕ} (hP : 2 ≤ P) (hY : height P k p ≤ Y)
    {A N : ℝ} (hN : 0 ≤ N)
    (h : A ^ 4 ≤ N ^ 4 * (P : ℝ) ^ k * price (D P k p) (G P k p) Y (threshold P k p)) :
    A ≤ N / (P : ℝ) ^ p := by
  apply le_of_pow_le_pow_left₀ (n := 4) (by decide) (div_nonneg hN (by positivity))
  calc
    A ^ 4 ≤ N ^ 4 * ((P : ℝ) ^ k * price (D P k p) (G P k p) Y (threshold P k p)) := by
      simpa only [mul_assoc] using h
    _ ≤ N ^ 4 * (1 / ((P : ℝ) ^ p) ^ 4) :=
      mul_le_mul_of_nonneg_left (calibrated_price_le hP hY) (by positivity)
    _ = (N / (P : ℝ) ^ p) ^ 4 := by rw [div_pow, ← mul_div_assoc, mul_one]

/-- Two legs with saving `p` absorb a loss `r`, two inverse-threshold factors
of cost `u`, and the coefficient `8` (since `8 ≤ P^3`). -/
theorem two_leg_of_saving {P p r u : ℕ} {A B N R τ : ℝ}
    (hP : 2 ≤ P) (hN : 0 ≤ N) (hR : 0 ≤ R)
    (hNR : N ≤ (P : ℝ) ^ r * R) (hτ : 1 ≤ (P : ℝ) ^ u * τ)
    (hp : r + 2 * u + 3 ≤ p) (hA : A ≤ N / (P : ℝ) ^ p) (hB : B ≤ N / (P : ℝ) ^ p) :
    4 * (A + B) ≤ R * τ ^ 2 := by
  have hP1 : 1 ≤ (P : ℝ) := by exact_mod_cast (show 1 ≤ P by omega)
  have hcost : (P : ℝ) ^ r * ((P : ℝ) ^ u) ^ 2 * 8 ≤ (P : ℝ) ^ p := calc
    _ ≤ (P : ℝ) ^ r * ((P : ℝ) ^ u) ^ 2 * (P : ℝ) ^ 3 :=
      mul_le_mul_of_nonneg_left (eight_le_cube hP) (by positivity)
    _ = (P : ℝ) ^ (r + 2 * u + 3) := by rw [pow_add, pow_add, Nat.mul_comm 2 u, pow_mul]
    _ ≤ _ := pow_le_pow_right₀ hP1 hp
  calc
    4 * (A + B) ≤ 8 * (N / (P : ℝ) ^ p) := by linarith only [hA, hB]
    _ = 8 * N / (P : ℝ) ^ p := (mul_div_assoc ..).symm
    _ ≤ R * τ ^ 2 := (div_le_iff₀ (pow_pos (zero_lt_one.trans_le hP1) p)).2 <| calc
      8 * N ≤ (8 * N) * ((P : ℝ) ^ u * τ) ^ 2 :=
        le_mul_of_one_le_right (by positivity) (one_le_pow₀ hτ)
      _ ≤ (8 * ((P : ℝ) ^ r * R)) * ((P : ℝ) ^ u * τ) ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hNR (by norm_num)) (sq_nonneg _)
      _ = R * τ ^ 2 * ((P : ℝ) ^ r * ((P : ℝ) ^ u) ^ 2 * 8) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hcost (by positivity)

end E773.TailScale5
