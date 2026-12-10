import Submission.SymmetricLift
import Submission.SplitPhase
import Submission.WeylPhaseLinear

/-! # Translation on symmetric boxes and linear coefficients of a physical quadratic

Translate the whole test function, keeping the box and its normalization fixed. Only the
boundary estimate uses the global unit bound; the phase error is measured on the original
box. In particular, the shift need not fit in either box.
-/

noncomputable section
namespace Erdos773.QuadShift
open Finset SplitMajor SplitPhase

private theorem shift_one (R : ℕ) (f : ℤ → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) :
    ‖boxMean R (fun x => f (x+1)) - boxMean R f‖ ≤ 2/(2*(R : ℝ)+1) := by
  have endpoints : (∑ x ∈ box R, (f x - f (x+1))) = f (-(R : ℤ)) - f ((R : ℤ)+1) := by
    rw [sum_Icc_eq_sum_Ico_add _ (show -(R : ℤ) ≤ R by omega), sum_Ico_int_sub R f]
    abel
  rw [norm_sub_rev, boxMean, boxMean, ← sub_div, ← sum_sub_distrib, endpoints,
    norm_div, Complex.norm_natCast, card_box]
  push_cast
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact (norm_sub_le ..).trans (by linarith only [hf (-(R : ℤ)), hf ((R : ℤ)+1)])

private theorem shift_nat (R n : ℕ) (f : ℤ → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) :
    ‖boxMean R (fun x => f (x+(n : ℤ))) - boxMean R f‖ ≤ 2*(n : ℝ)/(2*(R : ℝ)+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have step : ‖boxMean R (fun x => f (x+((n+1 : ℕ) : ℤ))) -
        boxMean R (fun x => f (x+(n : ℤ)))‖ ≤ 2/(2*(R : ℝ)+1) := by
      simpa only [Nat.cast_add_one, add_assoc, add_comm (1 : ℤ) (n : ℤ)] using
        shift_one R (fun x => f (x+n)) (fun x => hf _)
    calc
      _ ≤ _ := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add step ih)
      _ = _ := by push_cast; ring

/-- Translation of a unit-bounded function by any signed integer. No fit assumption. -/
theorem shift_boxMean (R : ℕ) (h : ℤ) (f : ℤ → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) :
    ‖boxMean R (fun x => f (x+h)) - boxMean R f‖ ≤ 2 * |(h : ℝ)| / (2*(R : ℝ)+1) := by
  obtain ⟨n, rfl | rfl⟩ := h.eq_nat_or_neg
  · simpa only [Int.cast_natCast, Nat.abs_cast] using shift_nat R n f hf
  · rw [norm_sub_rev]
    simpa only [Int.cast_neg, Int.cast_natCast, abs_neg, Nat.abs_cast, add_neg_cancel_right] using
      shift_nat R n (fun x => f (x + -(n : ℤ))) (fun x => hf _)

/-- The physical polynomial, evaluated on signed integer coordinates, in turns. -/
def phase (C1 C2 D A E K : ℝ) (x y : ℤ) : ℝ :=
  C1*(x : ℝ)^2 + C2*(y : ℝ)^2 + D*x*y + A*x + E*y + K

/-- The separately normalized rectangular mean of the positive turn of `phase`. -/
def avg (R V : ℕ) (C1 C2 D A E K : ℝ) : ℂ :=
  boxMean R (fun x => boxMean V (fun y => turn (phase C1 C2 D A E K x y)))

private theorem mul_boxMean (u : ℂ) (R : ℕ) (f : ℤ → ℂ) :
    u * boxMean R f = boxMean R (fun x => u * f x) := by
  simp only [boxMean, ← mul_sum, mul_div_assoc]

/-- Removing the *integer* part of the increment leaves just the two residuals.
Only the unshifted point is required to lie in the box. -/
private theorem shift_atom {R V q : ℕ} {C1 C2 D A E K β2 βm : ℝ} {kC kD x y : ℤ}
    (hx : x ∈ box R) (hy : y ∈ box V)
    (hC : |(q : ℝ)*C1 - kC| ≤ β2) (hD : |(q : ℝ)*D - kD| ≤ βm) :
    ‖turn ((q : ℝ)*A) * turn (phase C1 C2 D A E K x y) -
      turn (phase C1 C2 D A E K (x+q) y)‖ ≤
      2*Real.pi*(β2*(2*(R : ℝ)+q)+βm*V) := by
  let s := (q : ℝ)*A + phase C1 C2 D A E K x y
  let r := ((q : ℝ)*C1-kC)*(2*(x : ℝ)+q) + ((q : ℝ)*D-kD)*y
  let k : ℤ := kC*(2*x+q) + kD*y
  have he : phase C1 C2 D A E K (x+q) y = (s+r) + (k : ℝ) := by
    dsimp only [s, r, k, phase]
    push_cast
    ring
  have hk : Real.fourierChar (k : ℝ) = 1 := by
    rw [Real.fourierChar_apply', Circle.exp_two_pi_mul_int]
  have ht : turn (phase C1 C2 D A E K (x+q) y) = turn (s+r) := by
    rw [he]
    simp only [turn, AddChar.map_add_eq_mul, hk, mul_one]
  have hs : turn ((q : ℝ)*A) * turn (phase C1 C2 D A E K x y) = turn s := by
    simp only [s, turn, AddChar.map_add_eq_mul, Circle.coe_mul]
  have hfac : |2*(x : ℝ)+q| ≤ 2*(R : ℝ)+q := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), Nat.abs_cast]
    exact add_le_add_left (mul_le_mul_of_nonneg_left (abs_real_le_of_mem_box hx) (by norm_num)) _
  rw [hs, ht, norm_sub_rev]
  refine (norm_turn_sub_le _ _).trans ?_
  rw [add_sub_cancel_left]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  exact add_le_add (mul_le_mul hC hfac (abs_nonneg _) ((abs_nonneg _).trans hC))
    (mul_le_mul hD (abs_real_le_of_mem_box hy) (abs_nonneg _) ((abs_nonneg _).trans hD))

/-- The linear chord times the *actual mean*, before dividing by a lower bound on it. -/
theorem chord_A_mul_avg_le {R V q : ℕ} {C1 C2 D A E K β2 βm : ℝ} {kC kD : ℤ}
    (hq : 0 < q) (hC : |(q : ℝ)*C1 - kC| ≤ β2) (hD : |(q : ℝ)*D - kD| ≤ βm) :
    ‖(turn ((q : ℝ)*A) - 1) * avg R V C1 C2 D A E K‖ ≤
      2*(q : ℝ)/(2*(R : ℝ)+1) + 2*Real.pi*(β2*(2*(R : ℝ)+q)+βm*V) := by
  let row (x : ℤ) := boxMean V (fun y => turn (phase C1 C2 D A E K x y))
  let moved := boxMean R (fun x => row (x+q))
  have hu (x : ℤ) : ‖row x‖ ≤ 1 := norm_boxMean_le (fun _ _ => (Circle.norm_coe _).le)
  have boundary : ‖moved - boxMean R row‖ ≤ 2*(q : ℝ)/(2*(R : ℝ)+1) := by
    simpa only [moved, Int.cast_natCast, abs_of_pos (show 0 < (q : ℝ) by exact_mod_cast hq)]
      using shift_boxMean R q row hu
  have variation : ‖turn ((q : ℝ)*A) * boxMean R row - moved‖ ≤
      2*Real.pi*(β2*(2*(R : ℝ)+q)+βm*V) := by
    rw [mul_boxMean]
    apply norm_boxMean_sub_le
    intro x hx
    dsimp only [row]
    rw [mul_boxMean]
    exact norm_boxMean_sub_le (fun _ hy => shift_atom hx hy hC hD)
  rw [sub_mul, one_mul, add_comm]
  exact (norm_sub_le_norm_sub_add_norm_sub _ moved _).trans (add_le_add variation boundary)

/-- A large mean detects `q*A` modulo one if `q*C1` and `q*D` are near integers.
There is no condition on `C2`, on the other linear coefficient, or on `K`. -/
theorem detect_A {R V q : ℕ} {C1 C2 D A E K δ β2 βm : ℝ} {kC kD : ℤ}
    (hq : 0 < q) (hδ : 0 < δ) (hbig : δ ≤ ‖avg R V C1 C2 D A E K‖)
    (hC : |(q : ℝ)*C1 - kC| ≤ β2) (hD : |(q : ℝ)*D - kD| ≤ βm) :
    |(q : ℝ)*A - round ((q : ℝ)*A)| ≤
      (2*(q : ℝ)/(2*(R : ℝ)+1) + 2*Real.pi*(β2*(2*(R : ℝ)+q)+βm*V))/δ := by
  have chord : |(q : ℝ)*A - round ((q : ℝ)*A)| ≤ ‖turn ((q : ℝ)*A) - 1‖ := calc
    _ ≤ 4 * |(q : ℝ)*A - round ((q : ℝ)*A)| := le_mul_of_one_le_left (abs_nonneg _) (by norm_num)
    _ ≤ _ := Weyl.fourierChar_chord_lower _
  apply (le_div_iff₀ hδ).mpr
  refine (mul_le_mul chord hbig hδ.le (norm_nonneg _)).trans ?_
  rw [← norm_mul]
  exact chord_A_mul_avg_le hq hC hD

/-- Exchanging the two coordinates transposes the box and the pure coefficients. -/
theorem avg_swap (R V : ℕ) (C1 C2 D A E K : ℝ) :
    avg R V C1 C2 D A E K = avg V R C2 C1 D E A K := by
  unfold avg
  rw [boxMean_comm]
  apply boxMean_congr
  intro y _
  apply boxMean_congr
  intro x _
  apply congrArg turn
  unfold phase
  ring

/-- The second-coordinate detector, independent of `C1`. -/
theorem detect_E {R V q : ℕ} {C1 C2 D A E K δ β2 βm : ℝ} {kC kD : ℤ}
    (hq : 0 < q) (hδ : 0 < δ) (hbig : δ ≤ ‖avg R V C1 C2 D A E K‖)
    (hC : |(q : ℝ)*C2 - kC| ≤ β2) (hD : |(q : ℝ)*D - kD| ≤ βm) :
    |(q : ℝ)*E - round ((q : ℝ)*E)| ≤
      (2*(q : ℝ)/(2*(V : ℝ)+1) + 2*Real.pi*(β2*(2*(V : ℝ)+q)+βm*R))/δ := by
  rw [avg_swap] at hbig
  exact detect_A hq hδ hbig hC hD

end Erdos773.QuadShift
end
