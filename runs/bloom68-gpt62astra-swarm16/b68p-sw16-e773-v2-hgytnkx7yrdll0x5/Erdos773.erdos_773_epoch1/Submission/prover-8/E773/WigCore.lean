import Submission.E773.Base

/-! Wigner correlations on the signed integer interval and exact alias-free quadrature. -/
noncomputable section
namespace E773.Wig
open Finset

def W (Y : ℕ) (v : Wave) (h : ℤ) (t : ℝ) : ℂ :=
  mean Y (fun z => v (z+h)*star (v z)*e (t*(z:ℝ)))

lemma phase_add (x y : ℝ) : e (x+y) = e x * e y := by
  unfold e
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma phase_neg (x : ℝ) : e (-x) = star (e x) := by
  unfold e
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp [map_ofNat]

lemma phase_norm (x : ℝ) : ‖e x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

private lemma phase_nat_mul (x : ℝ) (j : ℕ) : e ((j:ℝ)*x) = e x ^ j := by
  unfold e
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

lemma grid_orth {D : ℕ} (hD : D ≠ 0) (n : ℤ) (hn : |n| < (D:ℤ)) :
    (∑ j ∈ Finset.range D, e ((j:ℝ)/(D:ℝ)*(n:ℝ))) / (D:ℂ) = if n=0 then 1 else 0 := by
  have hDR : (D : ℝ) ≠ 0 := by exact_mod_cast hD
  have hDC : (D : ℂ) ≠ 0 := by exact_mod_cast hD
  by_cases h0 : n = 0
  · subst n
    simp [e, hDC]
  rw [if_neg h0]
  have hn1 : e ((n:ℝ)/(D:ℝ)) ≠ 1 := by
    intro he
    obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp he
    have hr : 2*Real.pi*((n:ℝ)/(D:ℝ)) = (m:ℝ)*(2*Real.pi) := by
      simpa [Complex.mul_im, Complex.mul_re] using congrArg Complex.im hm
    have ht : (n:ℝ)/(D:ℝ) = (m:ℝ) :=
      mul_left_cancel₀ (show 2 * Real.pi ≠ 0 by positivity) (by simpa [mul_comm (m:ℝ)] using hr)
    have hdvd : (D:ℤ) ∣ n := ⟨m, by exact_mod_cast ((div_eq_iff hDR).mp ht).trans (mul_comm _ _)⟩
    have hlt : n.natAbs < D := by
      exact_mod_cast (show (n.natAbs:ℤ) < (D:ℤ) by simpa only [Int.natCast_natAbs] using hn)
    exact h0 (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdvd hlt)
  have hj (j : ℕ) : e ((j:ℝ)/(D:ℝ)*(n:ℝ)) = e ((n:ℝ)/(D:ℝ)) ^ j := by
    rw [← phase_nat_mul]
    congr 1
    ring
  have hp : e ((n:ℝ)/(D:ℝ)) ^ D = 1 := by
    rw [← phase_nat_mul, show (D:ℝ)*((n:ℝ)/(D:ℝ)) = (n:ℝ) by field_simp]
    unfold e
    convert Complex.exp_int_mul_two_pi_mul_I n using 2
    push_cast
    ring
  simp_rw [hj]
  rw [geom_sum_eq hn1, hp]
  simp
end E773.Wig
