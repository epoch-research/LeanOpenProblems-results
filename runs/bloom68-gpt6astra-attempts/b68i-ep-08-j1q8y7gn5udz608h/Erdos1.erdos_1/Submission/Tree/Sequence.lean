import Submission.Tree.Basic

/-!
# Arithmetic of the auxiliary tree sequence

Positivity, oddness and coprimality, and the averaging property of the auxiliary
tree. The quantitative bounds use reciprocal increments and an Archimedean
choice of a square height; no limiting argument is needed.
-/

namespace ErdosTree

/-! Basic arithmetic and positivity for the auxiliary sequence. -/

theorem mass_pos (h : ℕ) : 0 < mass h := by
  exact pow_pos (by norm_num) _

theorem codeSize_pos_lt_mass (h : ℕ) : 0 < codeSize h ∧ codeSize h < mass h := by
  induction h with
  | zero => norm_num
  | succ h ih =>
    have hm := mass_pos h
    have hd : 0 < 2 * mass h - codeSize h := by omega
    constructor
    · rw [codeSize_succ]
      exact Nat.mul_pos ih.1 hd
    · rw [codeSize_succ, mass_succ]
      calc
        codeSize h * (2 * mass h - codeSize h) ≤ codeSize h * (2 * mass h) :=
          Nat.mul_le_mul_left _ (Nat.sub_le _ _)
        _ < mass h * (2 * mass h) :=
          Nat.mul_lt_mul_of_pos_right ih.2 (by omega)
        _ = 2 * mass h ^ 2 := by ring

theorem codeSize_pos (h : ℕ) : 0 < codeSize h := (codeSize_pos_lt_mass h).1

theorem codeSize_lt_mass (h : ℕ) : codeSize h < mass h := (codeSize_pos_lt_mass h).2

theorem codeSize_le_twice_mass (h : ℕ) : codeSize h ≤ 2 * mass h := by
  have := codeSize_lt_mass h
  omega

/-- The defining recurrence, with the truncated subtraction removed. -/
theorem codeSize_succ_int (h : ℕ) :
    (codeSize (h + 1) : ℤ) = (codeSize h : ℤ) * (2 * (mass h : ℤ) - codeSize h) := by
  rw [codeSize_succ, Nat.cast_mul, Nat.cast_sub (codeSize_le_twice_mass h)]
  push_cast
  rfl

theorem codeSize_odd (h : ℕ) : Odd (codeSize h) := by
  induction h with
  | zero => exact odd_one
  | succ h ih =>
    rw [codeSize_succ]
    exact ih.mul (Nat.Even.sub_odd (codeSize_le_twice_mass h) (even_two_mul _) ih)

theorem codeSize_coprime_mass (h : ℕ) : Nat.Coprime (codeSize h) (mass h) := by
  exact (codeSize_odd h).coprime_two_right.pow_right _

theorem auxiliary_pos (h : ℕ) : Tree.All (fun x : ℤ => 0 < x) (auxiliary h) := by
  induction h with
  | zero => norm_num [auxiliary, Tree.All]
  | succ h ih =>
    simp only [auxiliary, Tree.All]
    refine ⟨by exact_mod_cast codeSize_pos (h + 1), ?_, ?_⟩
    · rw [Tree.all_map]
      apply Tree.all_mono ih
      intro x hx
      have hd : (0 : ℤ) < (mass h : ℤ) - codeSize h := by
        exact sub_pos.mpr (by exact_mod_cast codeSize_lt_mass h)
      exact mul_pos (mul_pos (by norm_num) hd) hx
    · rw [Tree.all_map]
      apply Tree.all_mono ih
      intro x hx
      have hm : (0 : ℤ) < mass h := by exact_mod_cast mass_pos h
      exact mul_pos (mul_pos (by norm_num) hm) hx

theorem auxiliary_positive (h : ℕ) : Tree.All (fun x : ℤ => 0 < x) (auxiliary h) :=
  auxiliary_pos h

theorem auxiliary_averaging (h : ℕ) : Tree.Averaging (auxiliary h) := by
  induction h with
  | zero => trivial
  | succ h ih =>
    simp only [auxiliary, Tree.Averaging]
    refine ⟨?_, ?_, ?_⟩
    · simp only [Tree.root_map, auxiliary_root]
      rw [codeSize_succ_int]
      ring
    · simpa using Tree.averaging_affine ih (2 * ((mass h : ℤ) - codeSize h)) 0
    · simpa using Tree.averaging_affine ih (2 * (mass h : ℤ)) 0


/-! Quantitative estimates, obtained from reciprocal increments. -/

/-- The proportion of contrast signatures among all binary assignments. -/
noncomputable def codeRatio (h : ℕ) : ℝ := (codeSize h : ℝ) / mass h

@[simp] theorem codeRatio_zero : codeRatio 0 = 1 / 2 := by
  norm_num [codeRatio]

theorem codeRatio_pos (h : ℕ) : 0 < codeRatio h := by
  exact div_pos (by exact_mod_cast codeSize_pos h) (by exact_mod_cast mass_pos h)

theorem codeSize_succ_real (h : ℕ) :
    (codeSize (h + 1) : ℝ) = (codeSize h : ℝ) * (2 * (mass h : ℝ) - codeSize h) := by
  exact_mod_cast codeSize_succ_int h

theorem codeRatio_succ (h : ℕ) :
    codeRatio (h + 1) = codeRatio h * (1 - codeRatio h / 2) := by
  have hm : (mass h : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast mass_pos h)
  simp only [codeRatio, codeSize_succ_real, mass_succ, Nat.cast_mul, Nat.cast_ofNat,
    Nat.cast_pow]
  field_simp

theorem codeRatio_le_half (h : ℕ) : codeRatio h ≤ 1 / 2 := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [codeRatio_succ]
    nlinarith [sq_nonneg (codeRatio h)]

theorem codeRatio_recip_step (h : ℕ) :
    1 / codeRatio (h + 1) - 1 / codeRatio h = 1 / (2 - codeRatio h) := by
  have ha : codeRatio h ≠ 0 := ne_of_gt (codeRatio_pos h)
  have h₁ : 1 - codeRatio h / 2 ≠ 0 := by linarith [codeRatio_le_half h]
  have h₂ : 2 - codeRatio h ≠ 0 := by linarith [codeRatio_le_half h]
  rw [codeRatio_succ]
  field_simp
  ring

theorem codeRatio_recip_increment_bounds (h : ℕ) :
    1 / 2 ≤ 1 / codeRatio (h + 1) - 1 / codeRatio h ∧
      1 / codeRatio (h + 1) - 1 / codeRatio h ≤ 2 / 3 := by
  rw [codeRatio_recip_step]
  have hd : 0 < 2 - codeRatio h := by linarith [codeRatio_le_half h]
  constructor
  · apply (le_div_iff₀ hd).2
    linarith [codeRatio_pos h]
  · apply (div_le_iff₀ hd).2
    linarith [codeRatio_le_half h]

theorem codeRatio_recip_bounds (h : ℕ) :
    (h : ℝ) / 2 + 2 ≤ 1 / codeRatio h ∧
      1 / codeRatio h ≤ 2 * (h : ℝ) / 3 + 2 := by
  induction h with
  | zero => norm_num
  | succ h ih =>
    have hi := codeRatio_recip_increment_bounds h
    push_cast
    constructor <;> linarith [ih.1, ih.2, hi.1, hi.2]

theorem codeRatio_lower (h : ℕ) : 3 / (2 * (h : ℝ) + 6) ≤ codeRatio h := by
  have hd : 0 < 2 * (h : ℝ) + 6 := by positivity
  have hb := (div_le_iff₀ (codeRatio_pos h)).1 (codeRatio_recip_bounds h).2
  apply (div_le_iff₀ hd).2
  nlinarith

theorem codeRatio_upper (h : ℕ) : codeRatio h ≤ 2 / ((h : ℝ) + 4) := by
  have hd : 0 < (h : ℝ) + 4 := by positivity
  have hb := (le_div_iff₀ (codeRatio_pos h)).1 (codeRatio_recip_bounds h).1
  apply (le_div_iff₀ hd).2
  nlinarith

theorem codeRatio_bounds (h : ℕ) :
    3 / (2 * (h : ℝ) + 6) ≤ codeRatio h ∧ codeRatio h ≤ 2 / ((h : ℝ) + 4) :=
  ⟨codeRatio_lower h, codeRatio_upper h⟩

/-- The deliberately loose comparison needed for the square-height lift. -/
theorem codeRatio_square_comparison (r : ℕ) (hr : 1 ≤ r) :
    codeRatio r ≤ (2 * (r : ℝ)) * codeRatio (r * r) := by
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hd₁ : 0 < (r : ℝ) + 4 := by positivity
  have hd₂ : 0 < 2 * (r : ℝ) ^ 2 + 6 := by positivity
  have hc : 2 / ((r : ℝ) + 4) ≤ (2 * (r : ℝ)) * (3 / (2 * (r : ℝ) ^ 2 + 6)) := by
    rw [← mul_div_assoc]
    apply (div_le_div_iff₀ hd₁ hd₂).2
    nlinarith [sq_nonneg (r : ℝ)]
  calc
    codeRatio r ≤ 2 / ((r : ℝ) + 4) := codeRatio_upper r
    _ ≤ (2 * (r : ℝ)) * (3 / (2 * (r : ℝ) ^ 2 + 6)) := hc
    _ ≤ (2 * (r : ℝ)) * codeRatio (r * r) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      simpa [pow_two] using codeRatio_lower (r * r)

theorem codeSize_square_comparison (r : ℕ) (hr : 1 ≤ r) :
    codeSize r * mass (r * r) ≤ (2 * r) * codeSize (r * r) * mass r := by
  have hm₁ : (0 : ℝ) < mass r := by exact_mod_cast mass_pos r
  have hm₂ : (0 : ℝ) < mass (r * r) := by exact_mod_cast mass_pos (r * r)
  have hc := codeRatio_square_comparison r hr
  unfold codeRatio at hc
  rw [← mul_div_assoc] at hc
  have hc' := (div_le_div_iff₀ hm₁ hm₂).1 hc
  exact_mod_cast hc'

theorem square_sub_add (r : ℕ) : r * r - r + r = r * r := by
  exact Nat.sub_add_cancel (Nat.le_mul_self r)


/-- The explicit bound for the final family's maximum divided by `2 * mass`. -/
theorem square_final_ratio_bound (r : ℕ) :
    (3 * (2 * r + 2) * codeSize (r * r) : ℝ) / (2 * mass (r * r)) ≤
      6 * ((r : ℝ) + 1) / ((r : ℝ) ^ 2 + 4) := by
  have hm : (mass (r * r) : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast mass_pos (r * r))
  have hb : 3 * ((r : ℝ) + 1) * codeRatio (r * r) ≤
      3 * ((r : ℝ) + 1) * (2 / ((r : ℝ) ^ 2 + 4)) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simpa [pow_two] using codeRatio_upper (r * r)
  calc
    _ = 3 * ((r : ℝ) + 1) * codeRatio (r * r) := by
      unfold codeRatio
      field_simp
    _ ≤ 3 * ((r : ℝ) + 1) * (2 / ((r : ℝ) ^ 2 + 4)) := hb
    _ = _ := by ring

/-- An elementary estimate replacing any appeal to limits. -/
theorem square_decay_bound (r : ℕ) (hr : 1 ≤ r) :
    6 * ((r : ℝ) + 1) / ((r : ℝ) ^ 2 + 4) ≤ 12 / (r : ℝ) := by
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hr₀ : (0 : ℝ) < r := by linarith
  have hd : 0 < (r : ℝ) ^ 2 + 4 := by positivity
  apply (div_le_div_iff₀ hd hr₀).2
  nlinarith [sq_nonneg ((r : ℝ) - 1)]

/-- Square heights make the final maximum smaller than any prescribed positive
multiple of the ambient binary-assignment count. -/
theorem exists_small_square_height (ε : ℝ) (hε : 0 < ε) :
    ∃ r : ℕ, 1 ≤ r ∧
      (3 * (2 * r + 2) * codeSize (r * r) : ℝ) < ε * (2 * mass (r * r)) := by
  obtain ⟨r, hr⟩ := exists_nat_gt (12 / ε)
  have hr₀ : (0 : ℝ) < r := lt_trans (div_pos (by norm_num) hε) hr
  have hr₁ : 1 ≤ r := by
    have : 0 < r := by exact_mod_cast hr₀
    omega
  have he : 12 / (r : ℝ) < ε := by
    apply (div_lt_iff₀ hr₀).2
    have := (div_lt_iff₀ hε).1 hr
    nlinarith
  have hb : (3 * (2 * r + 2) * codeSize (r * r) : ℝ) / (2 * mass (r * r)) < ε :=
    lt_of_le_of_lt ((square_final_ratio_bound r).trans (square_decay_bound r hr₁)) he
  refine ⟨r, hr₁, (div_lt_iff₀ ?_).1 hb⟩
  have hm : (0 : ℝ) < mass (r * r) := by exact_mod_cast mass_pos (r * r)
  positivity

end ErdosTree
