import Submission.TreeDefs

/-! Positive parameters, recurrences, and power-of-two divisibility for the tree construction. -/

namespace TreeDSS

theorem p_pos (k : ℕ) : 0 < p k := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [p_succ]
      exact Nat.mul_pos ih (lt_of_lt_of_le ih (Nat.le_add_right _ _))

theorem q_pos (k : ℕ) : 0 < q k := by
  cases k with
  | zero => simp
  | succ k =>
      rw [q_succ]
      exact lt_of_lt_of_le (p_pos (k + 1)) (Nat.le_add_right _ _)

theorem N_pos (k : ℕ) : 0 < N k := by
  exact lt_of_lt_of_le (p_pos k) (Nat.le_add_right _ _)

theorem D_pos (k : ℕ) : 0 < D k := by
  exact pow_pos (by norm_num) _

theorem p_le_N (k : ℕ) : p k ≤ N k := Nat.le_add_right _ _

theorem q_le_N (k : ℕ) : q k ≤ N k := Nat.le_add_left _ _

theorem N_succ (k : ℕ) : N (k + 1) = 2 * (N k) ^ 2 := by
  simp only [N, q_succ, p_succ]
  ring

theorem D_succ (k : ℕ) : D (k + 1) = 2 * D k := by
  simp only [D, pow_succ]
  ring

theorem N_eq_pow_size (k : ℕ) : N k = 2 ^ size k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
      rw [N_succ, ih, size_succ, Nat.mul_comm 2 (size k), pow_add, pow_mul]
      ring

theorem D_dvd_N (k : ℕ) : D k ∣ N k := by
  induction k with
  | zero => simp
  | succ k ih =>
      obtain ⟨a, ha⟩ := ih
      refine ⟨a * N k, ?_⟩
      rw [D_succ, N_succ, ha]
      ring

end TreeDSS
