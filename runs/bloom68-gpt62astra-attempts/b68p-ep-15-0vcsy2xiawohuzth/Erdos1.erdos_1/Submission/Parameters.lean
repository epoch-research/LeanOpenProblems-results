import Submission.Framework

/-! Bounds, coprimality, and smallness of the rounding parameters. -/

namespace RootReset

theorem q_pos (b : ℕ) : 0 < q b := by
  unfold q
  positivity

theorem d_pos (b h : ℕ) : 0 < d b h := pow_pos (q_pos b) _

private theorem k₁_pos (b : ℕ) : 0 < k₁ b := by
  have : 0 < (2 : ℤ) ^ b := by positivity
  unfold k₁
  omega

private theorem k₂_pos (b : ℕ) : 0 < k₂ b := by
  unfold k₂
  positivity

theorem k₁_nonneg (b : ℕ) : 0 ≤ k₁ b := (k₁_pos b).le

theorem k₂_nonneg (b : ℕ) : 0 ≤ k₂ b := (k₂_pos b).le

theorem k_add (b : ℕ) : k₁ b + k₂ b = q b := by
  unfold k₁ k₂ q
  ring

theorem d_succ (b h : ℕ) : d b (h + 1) = (q b * d b h) ^ 2 := by
  simp only [d, r, pow_add, pow_one, pow_two]

private theorem m_bounds (b h : ℕ) : 0 < m b h ∧ m b h ≤ d b h := by
  induction h with
  | zero => simp [m, d, r]
  | succ h ih =>
    obtain ⟨hm, hmd⟩ := ih
    have hq := q_pos b
    have hd := d_pos b h
    have hkk := mul_nonneg (k₁_nonneg b) (k₂_nonneg b)
    have hlt : k₁ b * k₂ b < (q b) ^ 2 := by
      rw [← k_add]
      nlinarith only [mul_pos (k₁_pos b) (k₂_pos b), sq_nonneg (k₁ b), sq_nonneg (k₂ b)]
    have hcoef : k₁ b * k₂ b * m b h < (q b) ^ 2 * d b h :=
      (mul_le_mul_of_nonneg_left hmd hkk).trans_lt (mul_lt_mul_of_pos_right hlt hd)
    simp only [m, d_succ]
    constructor
    · nlinarith only [mul_pos (sub_pos.mpr hcoef) hm]
    · calc
        _ ≤ q b * (q b * d b h) * m b h := sub_le_self _ (mul_nonneg hkk (sq_nonneg _))
        _ ≤ q b * (q b * d b h) * d b h := mul_le_mul_of_nonneg_left hmd (by positivity)
        _ = _ := by ring

theorem m_pos (b h : ℕ) : 0 < m b h := (m_bounds b h).1

theorem m_le_d (b h : ℕ) : m b h ≤ d b h := (m_bounds b h).2

private theorem q_even (b : ℕ) : Even (q b) :=
  ⟨2 * (2 : ℤ) ^ b, by unfold q; ring⟩

private theorem k₁_odd (b : ℕ) : Odd (k₁ b) := (even_two_mul _).sub_odd odd_one

private theorem k₂_odd (b : ℕ) : Odd (k₂ b) := odd_two_mul_add_one _

private theorem m_odd (b h : ℕ) : Odd (m b h) := by
  induction h with
  | zero => exact odd_one
  | succ h ih =>
    exact (((q_even b).mul_right _).mul_right _).sub_odd
      (((k₁_odd b).mul (k₂_odd b)).mul ih.pow)

private theorem coprime_q_of_odd (b : ℕ) {a : ℤ} (ha : Odd a) : IsCoprime a (q b) := by
  have ht : IsCoprime a 2 := Int.isCoprime_two_right.mpr ha
  change IsCoprime a ((2 : ℤ) ^ 2 * (2 : ℤ) ^ b)
  exact ht.pow_right.mul_right ht.pow_right

theorem m_coprime (b h : ℕ) : IsCoprime (m b h) (q b) := coprime_q_of_odd b (m_odd b h)

theorem stage_coprime (b h : ℕ) : IsCoprime (q b * d b h - k₂ b * m b h) (q b * d b h) := by
  have hs := ((q_even b).mul_right (d b h)).sub_odd ((k₂_odd b).mul (m_odd b h))
  have hc := coprime_q_of_odd b hs
  exact hc.mul_right hc.pow_right

/-- Each quadratic decrease of a positive ratio increases its reciprocal by at least `c`. -/
private theorem reciprocal_bound (x : ℕ → ℝ) (c : ℝ) (hx : ∀ h, 0 < x h) (hx₀ : x 0 = 1)
    (hs : ∀ h, x (h + 1) = x h - c * (x h) ^ 2) (h : ℕ) :
    1 + (h : ℝ) * c ≤ 1 / x h := by
  induction h with
  | zero => simp [hx₀]
  | succ h ih =>
    have hstep : 1 / x h + c ≤ 1 / x (h + 1) := by
      apply (le_div_iff₀ (hx _)).mpr
      calc
        _ = 1 - (c * x h) ^ 2 := by
          rw [hs]
          field_simp [(hx h).ne']
          ring
        _ ≤ 1 := sub_le_self _ (sq_nonneg _)
    rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc]
    exact (add_le_add_left ih c).trans hstep

private theorem exists_ratio_le (b : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ h : ℕ, (m b h : ℝ) / (d b h : ℝ) ≤ ε := by
  let x (h : ℕ) : ℝ := (m b h : ℝ) / (d b h : ℝ)
  let c : ℝ := (k₁ b : ℝ) * (k₂ b : ℝ) / (q b : ℝ) ^ 2
  have hx (h : ℕ) : 0 < x h :=
    div_pos (by exact_mod_cast m_pos b h) (by exact_mod_cast d_pos b h)
  have hx₀ : x 0 = 1 := by simp [x, m, d, r]
  have hq : 0 < (q b : ℝ) := by exact_mod_cast q_pos b
  have hc : 0 < c := by
    have hk₁ : 0 < (k₁ b : ℝ) := by exact_mod_cast k₁_pos b
    have hk₂ : 0 < (k₂ b : ℝ) := by exact_mod_cast k₂_pos b
    exact div_pos (mul_pos hk₁ hk₂) (pow_pos hq _)
  have hs (h : ℕ) : x (h + 1) = x h - c * (x h) ^ 2 := by
    have hd : (d b h : ℝ) ≠ 0 := by exact_mod_cast (d_pos b h).ne'
    simp only [x, c, m, d_succ, Int.cast_sub, Int.cast_mul, Int.cast_pow]
    field_simp [hd, hq.ne']
  obtain ⟨h, hh⟩ := exists_nat_gt ((1 / ε) / c)
  refine ⟨h, le_of_one_div_le_one_div hε ?_⟩
  calc
    1 / ε ≤ (h : ℝ) * c := ((div_lt_iff₀ hc).mp hh).le
    _ ≤ 1 + (h : ℝ) * c := le_add_of_nonneg_left zero_le_one
    _ ≤ 1 / x h := reciprocal_bound x c hx hx₀ hs h

theorem exists_small {C : ℝ} (hC : 0 < C) :
    ∃ b h : ℕ, (m b h : ℝ) / (d b h : ℝ) + 1 / (q b : ℝ) ≤ C := by
  have hε := half_pos hC
  obtain ⟨b, hb⟩ := pow_unbounded_of_one_lt (1 / (C / 2)) (by norm_num : (1 : ℝ) < 2)
  have hq : 0 < (q b : ℝ) := by exact_mod_cast q_pos b
  have hbq : 1 / (q b : ℝ) ≤ C / 2 := by
    apply (one_div_le hq hε).mpr
    calc
      _ ≤ (2 : ℝ) ^ b := hb.le
      _ ≤ (q b : ℝ) := by
        simp only [q, Int.cast_mul, Int.cast_ofNat, Int.cast_pow]
        linarith only [show 0 < (2 : ℝ) ^ b by positivity]
  obtain ⟨h, hh⟩ := exists_ratio_le b hε
  exact ⟨b, h, (add_le_add hh hbq).trans_eq (add_halves C)⟩

end RootReset
