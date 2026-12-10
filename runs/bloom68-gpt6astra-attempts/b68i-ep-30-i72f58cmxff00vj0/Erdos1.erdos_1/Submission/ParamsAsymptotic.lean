import Submission.ParamsCore

/-! Elementary quantitative bounds giving arbitrarily small parameter ratios. -/

namespace TreeDSS

/-- A polynomial decay estimate for the density of minimal configurations. -/
theorem p_decay_bound (k : ℕ) : (k + 4) * p k ≤ 2 * N k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
      have hkp : (k + 2) * p k ≤ 2 * q k := by
        dsimp [N] at ih
        nlinarith only [ih]
      have hm := Nat.mul_le_mul_right (p k + 2 * q k) hkp
      rw [p_succ, N_succ]
      dsimp only [N]
      nlinarith only [hm, Nat.zero_le (p k ^ 2)]

theorem D_lower_bound (k : ℕ) : k + 2 ≤ D k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
      rw [D_succ]
      omega

theorem p_ratio_le (k : ℕ) :
    (p k : ℝ) / (N k : ℝ) ≤ 2 / ((k : ℝ) + 4) := by
  have hn : (0 : ℝ) < N k := by exact_mod_cast N_pos k
  have hk : (0 : ℝ) < (k : ℝ) + 4 := by positivity
  have h : ((k : ℝ) + 4) * (p k : ℝ) ≤ 2 * (N k : ℝ) := by
    exact_mod_cast p_decay_bound k
  apply (div_le_div_iff₀ hn hk).2
  nlinarith only [h]

theorem ratio_le (k : ℕ) :
    ((p k : ℝ) + (N k : ℝ) / (D k : ℝ)) / (N k : ℝ) ≤
      3 / ((k : ℝ) + 2) := by
  have hn : (0 : ℝ) < N k := by exact_mod_cast N_pos k
  have hd : (0 : ℝ) < D k := by exact_mod_cast D_pos k
  have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  have hk4 : (0 : ℝ) < (k : ℝ) + 4 := by positivity
  have hD : (k : ℝ) + 2 ≤ (D k : ℝ) := by exact_mod_cast D_lower_bound k
  have hP : (2 : ℝ) / ((k : ℝ) + 4) ≤ 2 / ((k : ℝ) + 2) := by
    apply (div_le_div_iff₀ hk4 hk2).2
    linarith
  calc
    ((p k : ℝ) + (N k : ℝ) / (D k : ℝ)) / (N k : ℝ) =
        (p k : ℝ) / (N k : ℝ) + 1 / (D k : ℝ) := by
          field_simp [ne_of_gt hn, ne_of_gt hd]
    _ ≤ 2 / ((k : ℝ) + 2) + 1 / ((k : ℝ) + 2) :=
      add_le_add ((p_ratio_le k).trans hP) (one_div_le_one_div_of_le hk2 hD)
    _ = 3 / ((k : ℝ) + 2) := by ring

theorem exists_ratio_small (C : ℝ) (hC : 0 < C) :
    ∃ k, ((p k : ℝ) + (N k : ℝ) / (D k : ℝ)) / (N k : ℝ) < C := by
  obtain ⟨k, hk⟩ := exists_nat_gt (3 / C)
  refine ⟨k, (ratio_le k).trans_lt ?_⟩
  apply (div_lt_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 2)).2
  have h : (3 : ℝ) < (k : ℝ) * C := (div_lt_iff₀ hC).1 hk
  nlinarith only [h, hC]

end TreeDSS
