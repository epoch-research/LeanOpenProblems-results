import Submission.ParamsCore

/-! Oddness and coprimality of the complete-tree parameters. -/

namespace TreeDSS

theorem p_odd (k : ℕ) : Odd (p k) := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [p_succ]
      exact ih.mul (ih.add_even (even_two_mul _))

theorem q_odd (k : ℕ) : Odd (q k) := by
  cases k with
  | zero => simp
  | succ k =>
      rw [q_succ]
      exact (p_odd (k + 1)).add_even (even_two_mul _)

theorem p_N_coprime (k : ℕ) : Nat.Coprime (p k) (N k) := by
  rw [N_eq_pow_size]
  exact (p_odd k).coprime_two_right.pow_right _

theorem p_q_coprime (k : ℕ) : Nat.Coprime (p k) (q k) := by
  simpa only [N, Nat.coprime_self_add_right] using p_N_coprime k

end TreeDSS
