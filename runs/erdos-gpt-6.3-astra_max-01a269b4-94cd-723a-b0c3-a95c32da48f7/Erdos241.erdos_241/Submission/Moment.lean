import Submission.PairFourier
import Submission.Tangent

/-!
# Applying the dual trigonometric bound

At least 7394/100000 of the fourth power of the cardinality occurs among the first
320 nonzero frequencies. Retain these terms and their reflections when
bounding the collision count from below.
-/
open Real Finset
open Complex (I)

namespace Erdos241.Shifts
open Erdos241.Dual
variable {A : Finset ℕ} {N H L : ℕ}

noncomputable section

private def angle (L a : ℕ) : ℝ := 2 * π * a / L - π/2

private lemma angle_cos {a : ℕ} (ha : a ∈ Icc 1 N) (hN : 2*N ≤ L) (hl : 0 < L) :
    0 ≤ cos (angle L a) := by
  have h : 2 * (a:ℝ) ≤ L := by exact_mod_cast le_trans (Nat.mul_le_mul_left 2 (mem_Icc.mp ha).2) hN
  have ha' : 2*π*a/L ≤ π := by
    rw [div_le_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_left h pi_pos.le]
  apply cos_nonneg_of_neg_pi_div_two_le_of_le <;> unfold angle
  · linarith [show 0 ≤ 2*π*a/L by positivity]
  · linarith

private lemma coeff_proj (A : Finset ℕ) (L k : ℕ) :
    |∑ a ∈ A, cos (k * angle L a)| ≤ ‖coeff A L k‖ := by
  let z := Complex.exp (↑(-(k:ℝ)*(π/2)) * I)
  have hz : ‖z‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have he : (coeff A L k * z).re = ∑ a ∈ A, cos (k * angle L a) := by
    rw [coeff, sum_mul, Complex.re_sum]
    refine sum_congr rfl (fun a _ ↦ ?_)
    unfold angle z
    rw [wave_exp, ← Complex.exp_add, ← Complex.exp_ofReal_mul_I_re]
    push_cast
    congr 2
    ring
  simpa only [he, norm_mul, hz, mul_one] using Complex.abs_re_le_norm (coeff A L k * z)

private lemma coeff_line (A : Finset ℕ) (L k : ℕ) (d : ℝ) :
    (#A:ℝ)^3 * ∑ a ∈ A, line d (cos (k * angle L a)) ≤ ‖coeff A L k‖^4 := by
  have h := line_le (#A*d) (∑ a ∈ A, cos (k*angle L a))
  have h' := pow_le_pow_left₀ (abs_nonneg _) (coeff_proj A L k) 4
  rw [Even.pow_abs (by decide : Even 4)] at h'
  apply le_trans _ (h.trans h')
  simp only [line, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
  exact le_of_eq (by ring)

/-- Truncated fourth moments for a set supported on a semicircle. -/
lemma fourth (hs : A ⊆ Icc 1 N) (hN : 2*N ≤ L) (hl : 0 < L) :
    7394/100000 * (#A:ℝ)^4 ≤ ∑ i ∈ range 320, ‖coeff A L (i+1)‖^4 := by
  obtain ⟨d, hd⟩ := tangent
  have h := sum_le_sum (s := A) fun a ha ↦ hd _ (angle_cos (hs ha) hN hl)
  rw [sum_const, nsmul_eq_mul, sum_comm] at h
  have h' := mul_le_mul_of_nonneg_left h (show 0 ≤ (#A:ℝ)^3 by positivity)
  rw [mul_sum] at h'
  apply le_trans (le_trans (le_of_eq (by ring)) h')
  refine sum_le_sum (fun i _ ↦ ?_)
  simpa only [Nat.cast_add, Nat.cast_one] using coeff_line A L (i+1) (d i)

private lemma coeff_interval (hH : 640000*H ≤ L) (hl : 0 < L) {k : ℕ} (hk : k ≤ 320) :
    99999/100000 * (H:ℝ) ≤ ‖coeff (range H) L k‖ := by
  refine le_trans ?_ ((le_abs_self _).trans (Complex.abs_re_le_norm _))
  rw [coeff, Complex.re_sum]
  have h : ∀ a ∈ range H, (99999:ℝ)/100000 ≤ (wave L k a).re := by
    intro a ha
    have hw : 640000 * (a:ℝ) ≤ L := by
      exact_mod_cast (Nat.mul_le_mul_left _ (mem_range.mp ha).le).trans hH
    have hq : (k:ℝ) * (2*π*a/L) ≤ 1/250 := by
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      have hk' : (k:ℝ) ≤ 320 := by exact_mod_cast hk
      have h₁ := mul_le_mul_of_nonneg_right hk' (show 0 ≤ 2*π*a by positivity)
      have h₂ := mul_le_mul_of_nonneg_right pi_le_four (show 0 ≤ (a:ℝ) by positivity)
      linarith
    rw [wave_exp, Complex.exp_ofReal_mul_I_re]
    have hp := pow_le_pow_left₀ (by positivity) hq 2
    exact le_trans (by linarith) one_sub_sq_div_two_le_cos
  simpa [mul_comm] using sum_le_sum h

lemma weighted_fourth (hs : A ⊆ Icc 1 N) (hN : 2*N ≤ L) (hH : 640000*H ≤ L) (hl : 0 < L) :
    (99999/100000 * (H:ℝ))^2 * (7394/100000 * (#A:ℝ)^4) ≤ ∑ i ∈ range 320,
      ‖coeff A L (i+1)‖ ^ 4 * ‖coeff (range H) L (i+1)‖ ^ 2 := by
  have h := mul_le_mul_of_nonneg_left (fourth hs hN hl) (sq_nonneg (99999/100000 * (H:ℝ)))
  apply h.trans
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (coeff_interval hH hl (mem_range.mp hi)) 2) (by positivity)

/-- Improved shifted-pair estimate when the window is sufficiently short. -/
theorem window_fourier (hs : A ⊆ Icc 1 N) (hu : UniqueSums A 3)
    (hN : 640 < 2*N+H) (hH : 640000*H ≤ 2*N+H) :
    114787/100000 * (#A:ℝ)^4 * (H:ℝ)^2 ≤
      (2*N+(H:ℝ)) * (2 * (#A * (H:ℝ)^2 + (#A:ℝ)^3 * H)) := by
  have h := pair_low (K:=320) hs hN
  have hw := weighted_fourth hs (Nat.le_add_right _ _) hH (by omega)
  have hc : (#(collisions A H):ℝ) ≤ 2 * (#A * (H:ℝ)^2 + (#A:ℝ)^3 * H) := by
    exact_mod_cast collision_upper hu H
  push_cast at h
  apply le_trans _ (mul_le_mul_of_nonneg_left hc (by positivity))
  apply le_trans _ h
  linarith only [hw, show 0 ≤ (#A:ℝ)^4 * (H:ℝ)^2 by positivity]

end
end Erdos241.Shifts
