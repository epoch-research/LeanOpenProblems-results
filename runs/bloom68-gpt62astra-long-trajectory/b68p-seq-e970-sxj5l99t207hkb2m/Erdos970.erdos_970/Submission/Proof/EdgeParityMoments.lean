import Submission.Proof.EdgeParityHarmonic
import Submission.Proof.EdgeParitySquares

/-! # Signed log-height moments by convolution, without a prime number theorem -/

namespace Erdos970.Research.Brun.Edge.Parity
open Finset Real
noncomputable section

/-- Convolution of `lam(n)/n` with a function on nonnegative log heights. -/
def transform (f : ℝ → ℝ) (u : ℝ) : ℝ := ∑ n ∈ upTo u, lam n / n * f (u - log n)

/-- Each term of the transformed error costs at most `B / exp u`. -/
theorem transform_error {f g : ℝ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ v, 0 ≤ v → |f v - g v| ≤ B * exp (-v)) (u : ℝ) :
    |transform f u - transform g u| ≤ B := by
  simp only [transform, ← sum_sub_distrib, ← mul_sub]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum (g := fun _ => B * exp (-u)) fun n hn => ?_).trans ?_)
  · obtain ⟨hn0, hnu⟩ := mem_upTo.mp hn
    have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn0
    rw [abs_mul, abs_div, abs_lam hn0.ne', abs_of_pos hnR]
    calc
      _ ≤ (1 / n) * (B * exp (-(u - log n))) :=
        mul_le_mul_of_nonneg_left (h _ (sub_nonneg.mpr hnu)) (by positivity)
      _ = _ := by rw [neg_sub, exp_sub, exp_log hnR, exp_neg]; field_simp
  · rw [sum_const, nsmul_eq_mul, card_upTo]
    calc
      _ ≤ exp u * (B * exp (-u)) := mul_le_mul_of_nonneg_right (Nat.floor_le (exp_pos u).le) (by positivity)
      _ = _ := by rw [exp_neg]; field_simp

/-- Exact signed/ordinary convolution. After switching divisors, only squares remain. -/
theorem transform_H (j : ℕ) (u : ℝ) : transform (H j) u = squareMoment j u := by
  let F := fun k : ℕ => 1 / (k : ℝ) * ((u - log k)^j / j.factorial)
  calc
    _ = ∑ d ∈ Ioc 0 ⌊exp u⌋₊, ∑ m ∈ Ioc 0 (⌊exp u⌋₊ / d), lam d * F (d * m) := by
      refine sum_congr rfl fun d hd => ?_
      have hdR : 0 < (d : ℝ) := Nat.cast_pos.mpr (mem_upTo.mp hd).1
      have hc : upTo (u - log d) = Ioc 0 (⌊exp u⌋₊ / d) := by
        rw [upTo, exp_sub, exp_log hdR, Nat.floor_div_natCast]
      rw [H, moment, hc, mul_sum]
      refine sum_congr rfl fun m hm => ?_
      have hmR : 0 < (m : ℝ) := Nat.cast_pos.mpr (mem_Ioc.mp hm).1
      simp only [F, Nat.cast_mul, log_mul hdR.ne' hmR.ne', ← sub_sub, div_mul_eq_div_div]
      ring
    _ = ∑ k ∈ upTo u, (if IsSquare k then 1 else 0) * F k := divisor_switch _ _
    _ = ∑ r ∈ roots u, F (r^2) := sum_squares _ _
    _ = _ := by simp [squareMoment, squareWeight, F, Real.log_pow]

private lemma transform_linear (b u : ℝ) :
    transform (fun v => v + b) u = L 1 u + b * L 0 u := by
  simp only [transform, L, moment, pow_one, pow_zero, Nat.factorial_one, Nat.factorial_zero,
    Nat.cast_one, div_one, mul_one, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

private lemma transform_quadratic (b c u : ℝ) :
    transform (fun v => v^2/2 + b*v + c) u = L 2 u + b * L 1 u + c * L 0 u := by
  simp only [transform, L, moment, pow_one, pow_zero, Nat.factorial_two, Nat.factorial_one, Nat.factorial_zero,
    Nat.cast_ofNat, Nat.cast_one, div_one, mul_one, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

/-- A height-independent bound for the first signed moment. -/
def firstBudget : ℝ := C1 + 2 + |eulerMascheroniConstant| * 2

theorem L_one_bound (u : ℝ) : |L 1 u| ≤ firstBudget := by
  have h := transform_error (by norm_num : (0 : ℝ) ≤ 2) (fun _ hv => H_zero_error hv) u
  rw [transform_H, transform_linear] at h
  have hγ : |eulerMascheroniConstant * L 0 u| ≤ |eulerMascheroniConstant| * 2 := by
    rw [abs_mul]; gcongr; exact L_zero_bound u
  unfold firstBudget
  rw [abs_le] at h hγ ⊢
  have hs := abs_le.mp (squareMoment_zero_bound u)
  constructor <;> linarith

/-- A height-independent budget for the error about `C1 * u`. -/
def secondBudget : ℝ := squareLogBudget + 2 + |eulerMascheroniConstant| * firstBudget + |harmonicCorrection| * 2

/-- No undetermined coefficient of `u`: the slope is exactly `∑ 1/r²`. -/
theorem L_two_error {u : ℝ} (hu : 0 ≤ u) : |L 2 u - C1 * u| ≤ secondBudget := by
  have h := transform_error (by norm_num : (0 : ℝ) ≤ 2) (fun _ hv => H_one_error hv) u
  rw [transform_H, transform_quadratic] at h
  have hγ : |eulerMascheroniConstant * L 1 u| ≤ |eulerMascheroniConstant| * firstBudget := by
    rw [abs_mul]; gcongr; exact L_one_bound u
  have hC : |harmonicCorrection * L 0 u| ≤ |harmonicCorrection| * 2 := by
    rw [abs_mul]; gcongr; exact L_zero_bound u
  unfold secondBudget
  rw [abs_le] at h hγ hC ⊢
  have hs := abs_le.mp (squareMoment_one_error hu)
  constructor <;> linarith

end
end Erdos970.Research.Brun.Edge.Parity
