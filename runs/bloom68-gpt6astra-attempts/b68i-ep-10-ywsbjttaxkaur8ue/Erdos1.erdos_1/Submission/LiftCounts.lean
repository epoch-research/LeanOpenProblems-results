import Submission.AuditPacking

/-! Integer-only count estimates for the padded lift radix. -/
namespace Audit4c

theorem aCount_pos (t : ℕ) : 0 < aCount t := by
  induction t with
  | zero => norm_num
  | succ t ih => rw [aCount_succ]; positivity

theorem cCount_pos (t : ℕ) : 0 < cCount t := by
  induction t with
  | zero => norm_num
  | succ t ih => rw [cCount_succ]; nlinarith [aCount_pos t]

theorem bCount_pos (t : ℕ) : 0 < bCount t := by
  induction t with
  | zero => norm_num [bCount]
  | succ t ih => rw [bCount_next_factor]; exact mul_pos (add_pos (aCount_pos t) (cCount_pos t)) ih

theorem pCount_eq_add (t : ℕ) : pCount t = aCount t + bCount t := by
  unfold pCount bCount
  ring

theorem pCount_pos (t : ℕ) : 0 < pCount t := by
  rw [pCount_eq_add]
  exact add_pos (aCount_pos t) (bCount_pos t)

/-- A division-free reciprocal-decay invariant. -/
theorem count_decay (t : ℕ) : ((t : ℤ)+4) * bCount t ≤ 2*aCount t := by
  induction t with
  | zero => norm_num [bCount]
  | succ t ih =>
    have hnonneg := mul_nonneg (sub_nonneg.mpr ih)
      (show 0 ≤ 2*aCount t-bCount t by
        have ha := aCount_pos t
        have hc := cCount_pos t
        dsimp [bCount]
        omega)
    have hid : 4*aCount t*aCount t - (((t : ℤ)+4)+1)*bCount t*(2*aCount t-bCount t) =
        (2*aCount t-((t : ℤ)+4)*bCount t)*(2*aCount t-bCount t) + bCount t*bCount t := by ring
    have hb : bCount (t+1) = bCount t*(2*aCount t-bCount t) := by
      rw [bCount_next_factor]
      dsimp [bCount]
      ring
    rw [aCount_succ, hb]
    push_cast
    nlinarith [sq_nonneg (bCount t)]

/-- A padded integer radix: unlike the sharp width it needs only a triangle bound. -/
def paddedRadix (t : ℕ) : ℕ := (aCount t + 3*bCount t).toNat

@[simp] theorem paddedRadix_cast (t : ℕ) :
    (paddedRadix t : ℤ) = aCount t + 3*bCount t := by
  apply Int.toNat_of_nonneg
  have := aCount_pos t
  have := bCount_pos t
  omega

theorem paddedRadix_ge_two (t : ℕ) : 2 ≤ paddedRadix t := by
  have ha := aCount_pos t
  have hb := bCount_pos t
  have hd := paddedRadix_cast t
  omega

/-- The padded radix approaches the information bound at rate 6/(t+4). -/
theorem paddedRadix_real_bound (ε : ℝ) (hε : 0 < ε) (t : ℕ)
    (ht : 6 / ε ≤ (t : ℝ)+4) :
    (paddedRadix t : ℝ) ≤ (1+ε)*(aCount t : ℝ) := by
  have hd : (paddedRadix t : ℝ) = (aCount t : ℝ) + 3*(bCount t : ℝ) := by
    exact_mod_cast paddedRadix_cast t
  have hb : 0 < (bCount t : ℝ) := by exact_mod_cast bCount_pos t
  have hdec : ((t : ℝ)+4)*(bCount t : ℝ) ≤ 2*(aCount t : ℝ) := by
    exact_mod_cast count_decay t
  have hεt : 6 ≤ ε*((t : ℝ)+4) := by
    have := (div_le_iff₀ hε).mp ht
    nlinarith
  have hmul := mul_le_mul_of_nonneg_right hεt (le_of_lt hb)
  have hdecε := mul_le_mul_of_nonneg_left hdec (le_of_lt hε)
  rw [hd]
  nlinarith

end Audit4c
