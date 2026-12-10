import Submission.E773.RawUnsigned6
import Submission.E773.RawLaw14

/-! Actual nonzero Wigner hits of polynomial density from the signed physical count. -/

namespace E773

set_option exponentiation.threshold 400404 in
/-- The common-coordinate three-spectrum inverse with fixed exponent 400403. -/
theorem rawLaw6 : RawLaw := by
  refine ⟨400403, by decide, ?_⟩
  intro l K B hK he hl s F G x y hF hG hx hy eF eG bx by' hbig
  change K^(400403:ℕ) ≤ l at hl
  have hpos : 0 < K := (by decide : 0<2).trans_le hK.1
  have h6 : K^6 ≤ l := calc
    K^6 ≤ K^400403 := Nat.pow_le_pow_right hpos (by decide : 6≤400403)
    _ ≤ l := hl
  obtain ⟨S,hS,hcount,hrich⟩ := PruneConsumer.actual B hK he h6 hF hG hx hy eF eG bx by'
    (by simpa only [one_div] using hbig)
  refine ⟨S, ⟨hS.trans (RawMoments6.live_subset B _),
    fun r hr => RawMoments6.live_nonzero B (hS hr), ?_, ?_, ?_, ?_⟩⟩
  · have hm : (bigN l : ℝ)/(K:ℝ)^400403 ≤ S.card := by
      simpa only [one_div, ← div_eq_mul_inv] using hcount
    have hh := (div_le_iff₀ (show (0:ℝ)<(K:ℝ)^400403 by positivity)).mp hm
    rw [mul_comm] at hh
    exact_mod_cast hh
  · intro r hr
    have a := RawMoments6.live_geometry B (pow_pos hpos 30) (hS hr)
    have step : ((K^30 : ℕ):ℤ) ≤ ((K^400403 : ℕ):ℤ) := by
      exact_mod_cast Nat.pow_le_pow_right hpos (by decide : 30≤400403)
    exact ⟨a.frame.pos,a.frame.lt,a.frame.ub,
      a.trimmed.1.trans (mul_le_mul_of_nonneg_right step a.frame.pos_U.le),
      a.trimmed.2.trans (mul_le_mul_of_nonneg_right step a.frame.pos_V.le),a.frame.coprime_UV⟩
  · intro r hr
    exact Finset.mem_Icc.mpr (abs_le.mp (RawMoments6.live_shift_lt B (hS hr)).le)
  · intro r hr
    obtain ⟨t,htD,htU,htV⟩ := hrich r hr
    refine ⟨t, ?_, ?_, ?_⟩
    · simpa only [Nat.cast_pow,Raw6.amp] using htD
    · simpa only [Nat.cast_pow,Raw6.amp,norm_W_negFreqLag6] using htU
    · simpa only [Nat.cast_pow,Raw6.amp,norm_W_negFreqLag6] using htV

end E773
