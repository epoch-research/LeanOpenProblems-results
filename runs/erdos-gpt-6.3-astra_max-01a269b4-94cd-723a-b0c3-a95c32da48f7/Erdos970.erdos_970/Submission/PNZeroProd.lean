import Submission.PNZeroReg

/-!
# Trigonometric lower bound for Dirichlet L-functions

Shift horizontally to real part `1 + T⁻⁸⁰`. The bounds `T⁸¹` and `T⁹` for
the two other factors in the 3–4–1 inequality give `T⁻⁶³` for `L(s,χ)`
there. For the principal character, the loss from clearing the pole is
controlled relative to the weight. This is why a shift of this size works
uniformly in the height parameter.
-/

set_option autoImplicit false
noncomputable section
namespace E970.PN.Zero
open Complex DirichletCharacter

variable {T : ℝ} {k : ℕ} {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

private def side (T y : ℝ) : ℂ := 1 + ((1/T^80 : ℝ) : ℂ) + I * (y:ℂ)

private lemma side_re (T y : ℝ) : (side T y).re = 1 + 1/T^80 := by
  simp only [side, add_re, one_re, ofReal_re, mul_re, I_re, I_im, ofReal_im, zero_mul,
    mul_zero, sub_zero, add_zero]

private lemma side_im (T y : ℝ) : (side T y).im = y := by
  simp only [side, add_im, one_im, ofReal_im, mul_im, I_re, I_im, ofReal_re, zero_mul,
    one_mul, zero_add]

private lemma side_right (hT : 0 < T) (y : ℝ) : 1 < (side T y).re := by
  rw [side_re]
  exact lt_add_of_pos_right _ (by positivity)

private lemma side_ne (hT : 0 < T) (y : ℝ) : side T y ≠ 1 := by
  intro h
  have ht := side_right hT y
  rw [h, one_re] at ht
  exact lt_irrefl _ ht

private lemma side_box (hT : 1 ≤ T) {y : ℝ} (hy : |y| ≤ T^(k+1)) : side T y ∈ box T k := by
  have hT₀ := zero_lt_one.trans_le hT
  constructor
  · rw [side_re, add_sub_cancel_left, abs_of_pos (by positivity)]
    simpa using inv_antitone hT (show 1 ≤ 80 by decide)
  · rwa [side_im]

private lemma pole_le (χ : DirichletCharacter ℂ q) : ‖pole χ‖ ≤ 1 := by
  unfold pole
  split
  · rw [norm_div, norm_natCast, norm_natCast, div_le_one (Nat.cast_pos.mpr (NeZero.pos q))]
    exact Nat.cast_le.mpr (Nat.totient_le q)
  · simp

/-- An upper bound on the shifted line, given a bound for a possible pole. -/
private lemma side_upper (r : Regular T k χ) (hT : 3 ≤ T) {y : ℝ} (hy : |y| ≤ T^(k+1))
    {n : ℕ} (hn : 4 ≤ n) (h : χ ≠ 1 ∨ 1/T^n ≤ ‖side T y - 1‖) :
    ‖χ.LFunction (side T y)‖ ≤ T^(n+1) := by
  have hT₀ : 0 < T := by linarith
  have hT₁ : 1 ≤ T := by linarith
  have hf := (r.small _ (side_box hT₁ hy)).1
  have hp : ‖pole χ / (side T y - 1)‖ ≤ T^n := by
    rcases h with hχ|hd
    · rw [pole, if_neg hχ, zero_div, norm_zero]; positivity
    · rw [norm_div]
      exact (div_le_div₀ zero_le_one (pole_le χ) (by positivity) hd).trans_eq (one_div_one_div _)
  rw [r.eq _ (zero_lt_one.trans (side_right hT₀ y)) (side_ne hT₀ y)]
  refine (norm_add_le _ _).trans ?_
  calc
    _ ≤ T^n + T^n := add_le_add (hf.trans (pow_le_pow_right₀ hT₁ hn)) hp
    _ ≤ _ := by
      rw [pow_succ', ← two_mul]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

private lemma lower_of_product (hT : 0 < T) {A B C : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B) (hc : 0 ≤ C)
    (h : 1 ≤ A^3 * B^4 * C) (hu : A ≤ T^81) (hv : C ≤ T^9) : 1/T^63 ≤ B := by
  have h' : 1 ≤ (T^81)^3 * B^4 * T^9 := h.trans (by gcongr)
  rw [mul_right_comm, ← pow_mul, ← pow_add] at h'
  rw [div_le_iff₀' (by positivity)]
  apply (pow_le_pow_iff_left₀ zero_le_one (mul_nonneg (pow_nonneg hT.le 63) hb) (by decide : 4 ≠ 0)).mp
  rw [one_pow, mul_pow, ← pow_mul]
  exact h'

private lemma side_lower (r : ∀ ψ : DirichletCharacter ℂ q, Regular T k ψ)
    (hT : 3 ≤ T) {y : ℝ} (hy : |y| ≤ T^k) (h : χ^2 ≠ 1 ∨ 1/T^8 ≤ |y|) :
    1/T^63 ≤ ‖χ.LFunction (side T y)‖ := by
  have hT₀ : 0 < T := by linarith
  have h₁ : ‖(1 : DirichletCharacter ℂ q).LFunction (side T 0)‖ ≤ T^81 := by
    apply side_upper (r 1) hT (by rw [abs_zero]; positivity) (show 4 ≤ 80 by decide)
    right
    have hd := re_le_norm (side T 0 - 1)
    rwa [sub_re, side_re, one_re, add_sub_cancel_left] at hd
  have hy₂ : |2*y| ≤ T^(k+1) := by
    rw [abs_mul, abs_two, pow_succ']
    exact mul_le_mul (by linarith) hy (abs_nonneg _) hT₀.le
  have h₂ : ‖(χ^2).LFunction (side T (2*y))‖ ≤ T^9 := by
    apply side_upper (r (χ^2)) hT hy₂ (show 4 ≤ 8 by decide)
    refine h.imp_right fun ht ↦ ht.trans ?_
    have hd := abs_im_le_norm (side T (2*y) - 1)
    rw [sub_im, side_im, one_im, sub_zero, abs_mul, abs_two] at hd
    exact (le_mul_of_one_le_left (abs_nonneg _) (by norm_num)).trans hd
  refine lower_of_product hT₀ (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) ?_ h₁ h₂
  have hp := (χ.norm_LFunction_product_ge_one (by positivity : 0 < 1/T^80) y).le
  rw [norm_mul, norm_mul, norm_pow, norm_pow] at hp
  have he : side T (2*y) = 1 + ((1/T^80 : ℝ) : ℂ) + 2 * I * (y:ℂ) := by
    rw [side, ofReal_mul, ofReal_ofNat]
    ring
  rw [he]
  unfold side
  rw [ofReal_zero, mul_zero, add_zero]
  exact hp

private lemma side_dist (hT : 3 ≤ T) {s : ℂ} (hs : s ∈ band T k) :
    ‖side T s.im - s‖ ≤ 1/T^77 := by
  have hT₁ : 1 ≤ T := by linarith
  have hT₀ := zero_lt_one.trans_le hT₁
  refine (norm_le_abs_re_add_abs_im _).trans ?_
  rw [sub_re, side_re, sub_im, side_im, sub_self, abs_zero, add_zero,
    show 1 + 1/T^80 - s.re = 1/T^80 - (s.re - 1) by ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_of_pos (by positivity : 0 < 1/T^80)]
  have hs' := hs.1.trans (inv_antitone hT₁ (show 80 ≤ 100 by decide))
  exact ((add_le_add le_rfl hs').trans (double_div (by linarith : 2 ≤ T) 79 zero_le_one)).trans
    (inv_antitone hT₁ (by decide))

/-- Compare the weight at `s` with the pole-clearing multiplier at `z`. -/
private lemma weight_le (hT : 3 ≤ T) {s z : ℂ} (hd : ‖z-s‖ ≤ 1) (hl : 1/T^8 ≤ ‖D χ z‖) :
    weight χ s ≤ ‖D χ z‖ * T^9 := by
  have hT₁ : 1 ≤ T := by linarith
  have hT₀ := zero_lt_one.trans_le hT₁
  have h₁ := (div_le_iff₀ (by positivity : 0 < T^8)).mp hl
  have h₂ := le_mul_of_one_le_right (norm_nonneg (D χ z)) (one_le_pow₀ hT₁ (n := 8))
  have h₃ := (norm_sub_norm_le (D χ s) (D χ z)).trans (D_sub_le χ s z)
  rw [norm_sub_rev] at h₃
  rw [show (9:ℕ) = 8+1 from rfl, pow_succ, ← mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hT (by positivity))
  unfold weight
  linarith only [h₁, h₂, h₃, hd]

/-- All non-real characters, and all characters above the tiny-height range. -/
lemma product_lower (r : ∀ ψ : DirichletCharacter ℂ q, Regular T k ψ) (hT : 3 ≤ T)
    {s : ℂ} (hs : s ∈ band T k) (h : χ^2 ≠ 1 ∨ 1/T^8 ≤ |s.im|) :
    weight χ s / T^100 ≤ ‖(r χ).H s‖ := by
  have hT₁ : 1 ≤ T := by linarith
  have hT₀ := zero_lt_one.trans_le hT₁
  have hz := side_box hT₁ (y := s.im) (band_box hT₁ hs).2
  have hd := side_dist hT hs
  apply (r χ).transfer hT (band_box hT₁ hs) hz (n := 72) (by decide) hd
  have hD : 1/T^8 ≤ ‖D χ (side T s.im)‖ := by
    rw [D]
    split
    · next hχ =>
      have ht := h.resolve_left (by simp [hχ])
      have hh := abs_im_le_norm (side T s.im - 1)
      rw [sub_im, side_im, one_im, sub_zero] at hh
      exact ht.trans hh
    · rw [norm_one, div_le_one (by positivity)]
      exact one_le_pow₀ hT₁
  have hd₁ := hd.trans ((div_le_one (by positivity)).mpr (one_le_pow₀ hT₁))
  rw [(r χ).H_eq (box_pos hT hz) (side_ne hT₀ _), norm_mul]
  calc
    _ ≤ (‖D χ (side T s.im)‖ * T^9) / T^72 :=
      div_le_div_of_nonneg_right (weight_le hT hd₁ hD) (by positivity)
    _ = ‖D χ (side T s.im)‖ * (1/T^63) := by
      rw [show (72:ℕ) = 63+9 from rfl, pow_add, mul_div_mul_right _ _ (by positivity), mul_one_div]
    _ ≤ _ := mul_le_mul_of_nonneg_left (side_lower r hT hs.2 h) (norm_nonneg _)

end E970.PN.Zero
