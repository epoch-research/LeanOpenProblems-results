import Submission.Proof66.Work66.NearWeight
/-! The half-integer harmonic number used by the calibrated arc profile. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

noncomputable section
namespace E66.Weight
open Finset

def halfH (k : ℕ) : ℝ := ∑ a ∈ range k, ((a:ℝ)+1/2)⁻¹

theorem beta_halfH_control : Control beta halfH := by
  have hs (k : ℕ) : halfH (k+1) = halfH k + ((k:ℝ)+1/2)⁻¹ := sum_range_succ ..
  have hm (k : ℕ) : halfH k ≤ halfH (k+1) := by rw [hs, le_add_iff_nonneg_right]; positivity
  apply control_of_step (by norm_num [beta]) beta_step (by simp [halfH]) hm
  intro k
  rw [hs,add_sub_cancel_left]
  rcases k.eq_zero_or_pos with rfl | h
  · simp [halfH]
  · have h1 := monotone_nat_of_le_succ hm (show 1 ≤ k from h)
    have hh : halfH 1 = 2 := by norm_num [halfH]
    rw [hh] at h1
    calc (k:ℝ) * ((k:ℝ)+1/2)⁻¹ ≤ 1 := by rw [← div_eq_mul_inv, div_le_one (by positivity)]; linarith
      _ ≤ halfH k := by linarith
end E66.Weight
