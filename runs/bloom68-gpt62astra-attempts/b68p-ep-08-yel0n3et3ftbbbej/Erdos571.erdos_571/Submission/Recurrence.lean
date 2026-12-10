import Submission.DegreeExponent
namespace Erdos571
/-- Invert the degree-exponent recurrence. The numerator strictly decreases. -/
theorem cover_rationals (hzero : RealizesDegree 0)
    (hstep : ∀ {β : ℝ}, 0 ≤ β → β < 1 → RealizesDegree β → ∀ k : ℕ, RealizesDegree ((k:ℝ) + 2 - β)⁻¹)
    {α : ℚ} (hα : 1 ≤ α) (hα' : α < 2) : RealizesDegree ((α : ℝ) - 1) := by
  have natFrac (p : ℕ) : ∀ q : ℕ, p < q → RealizesDegree ((p : ℝ) / q) := by
    induction p using Nat.strong_induction_on with
    | h p ih =>
      intro q hpq
      by_cases hp : p = 0
      · simpa [hp] using hzero
      have hp0 := Nat.pos_of_ne_zero hp
      let s := (q - 1) / p
      let k := s - 1
      let r := (q - 1) % p
      let p' := p - (r + 1)
      have hs : 0 < s := Nat.div_pos (by omega) hp0
      have hr : r < p := Nat.mod_lt _ hp0
      have hp' : p' < p := Nat.sub_lt hp0 (Nat.zero_lt_succ r)
      have hdiv : r + p * s = q - 1 := Nat.mod_add_div _ _
      have hk : k + 2 = s + 1 := by dsimp only [k]; omega
      -- Keep the identity additive so it casts from ℕ to ℝ without subtraction.
      have hmul : (k + 2) * p = q + p' := by
        rw [hk, Nat.add_mul, Nat.one_mul, Nat.mul_comm s p]
        dsimp only [p']
        omega
      have hmulR : ((k : ℝ) + 2) * p = q + (p' : ℝ) := by exact_mod_cast hmul
      have hpR : (0 : ℝ) < p := by exact_mod_cast hp0
      have hb : (p' : ℝ) / p < 1 := (div_lt_one hpR).2 (by exact_mod_cast hp')
      have hratio : (k : ℝ) + 2 - (p' : ℝ) / p = (q : ℝ) / p := by
        apply (eq_div_iff hpR.ne').2
        rw [sub_mul, div_mul_cancel₀ _ hpR.ne', hmulR, add_sub_cancel_right]
      simpa only [hratio, inv_div] using
        hstep (div_nonneg (Nat.cast_nonneg p') hpR.le) hb (ih p' hp' p hp') k
  let x : ℚ := α - 1
  have hn : 0 ≤ x.num := Rat.num_nonneg.mpr (sub_nonneg.mpr hα)
  have hx : x < 1 := by dsimp only [x]; linarith only [hα']
  have hpq : x.num.toNat < x.den := (Int.toNat_lt hn).2 (Rat.num_lt_denom_iff.2 hx)
  have hxR : RealizesDegree (x : ℝ) := by
    rw [Rat.cast_def, ← Int.toNat_of_nonneg hn, Int.cast_natCast]
    exact natFrac _ _ hpq
  simpa only [x, Rat.cast_sub, Rat.cast_one] using hxR
end Erdos571
