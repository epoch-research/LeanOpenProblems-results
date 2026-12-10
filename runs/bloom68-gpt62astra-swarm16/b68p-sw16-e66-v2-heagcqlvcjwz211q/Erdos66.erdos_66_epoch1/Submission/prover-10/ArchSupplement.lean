import Submission.ArchBaseline

/-! # Monotonicity and boundary control of the antidiagonal interpolation kernel -/

namespace Erdos66.Arch

theorem arc_pair_step {a n : ℕ} (h : a + 1 ≤ n-a) :
    arc (a+1) * arc (n-(a+1)) ≤ arc a * arc (n-a) := by
  let b := n-(a+1)
  have hb : n-a = b+1 := by dsimp [b]; omega
  have hab : a ≤ b := by omega
  rw [hb, arc_succ a, arc_succ b]
  have hab' : (a:ℝ) ≤ b := by exact_mod_cast hab
  have hrat : ((a:ℝ)+1/2)/((a:ℝ)+1) ≤ ((b:ℝ)+1/2)/((b:ℝ)+1) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  change _ * arc a * arc b ≤ arc a * (_ * arc b)
  rw [mul_left_comm (arc a)]
  nlinarith [mul_le_mul_of_nonneg_right hrat (mul_nonneg (arc_pos a).le (arc_pos b).le)]

theorem arc_unit_density {P a n : ℕ} (hPa : P ≤ a) (ha : a ≤ n/2) :
    (P:ℝ) * arc a * arc (n-a) ≤ 2 * Real.sqrt (P / (n:ℝ)) := by
  by_cases hn : n = 0
  · subst n
    have hP : P = 0 := by omega
    simp [hP]
  have hn' : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hPa' : (P:ℝ) ≤ a := by exact_mod_cast hPa
  have han : 2*a ≤ n := by omega
  have han' : (2:ℝ)*a ≤ n := by exact_mod_cast han
  have hao : a ≤ n := by omega
  set b := n-a
  have hb : (b:ℝ) = n-a := Nat.cast_sub hao
  have hA := arc_sq_mul_le_one a
  have hB := arc_sq_mul_le_one b
  have hp : 0 ≤ (P:ℝ) := by positivity
  have hprod : arc a ^2*(a+1:ℝ) * (arc b ^2 * (b+1:ℝ)) ≤ 1 :=
    (mul_le_mul hA hB (by positivity) (by positivity)).trans_eq (one_mul 1)
  have hPn : P*(n:ℝ) ≤ (a+1:ℝ) * (b+1:ℝ) * 4 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hPa') hn'.le, mul_nonneg (sub_nonneg.mpr han') (by positivity : 0 ≤ (a:ℝ)), show (0:ℝ) ≤ a by positivity]
  have hsq : ((P:ℝ)*arc a*arc b)^2 ≤ 4*((P:ℝ)/n) := by
    rw [←mul_div_assoc, le_div_iff₀ hn']
    nlinarith [mul_le_mul_of_nonneg_right hprod (show 0 ≤ (4:ℝ)*P by positivity),mul_le_mul_of_nonneg_right hPn (show 0 ≤ (P:ℝ) * (arc a)^2 * (arc b)^2 by positivity)]
  have hsq' := Real.sq_sqrt (div_nonneg hp hn'.le)
  have hnn : 0 ≤ Real.sqrt (P/(n:ℝ)) := Real.sqrt_nonneg _
  by_contra! he
  nlinarith [mul_pos (sub_pos.mpr he) (add_pos_of_pos_of_nonneg (show 0 < (P:ℝ)*arc a*arc b by linarith) (show 0 ≤ 2*Real.sqrt (P/(n:ℝ)) by positivity))]

end Erdos66.Arch
