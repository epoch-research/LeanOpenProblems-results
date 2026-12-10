import Submission.PhaseGapDigits
import Submission.PhaseGapRadius

/-! Angular separation dominates radius differences between different labels
of the same bank, for every occurrence satisfying the digit estimates. -/

namespace Erdos97.Counter

theorem angle_small {p : Occ} (hp : HasDigits p) : |p.2| < 1 / 100 :=
  PhaseGapData.angle_bound hp

/-- Apply the cubic sine bound at the nonnegative half-angle. On this interval
`sin x ≥ (99/100)x`, which suffices in `1 - cos (2*x) = 2*(sin x)^2`. -/
private theorem cos_drop {t : ℝ} (ht : |t| ≤ 2 / 100) :
    49 / 100 * t^2 ≤ 1 - Real.cos t := by
  let x := |t| / 2
  have hx₀ : 0 ≤ x := by dsimp [x]; positivity
  have hx : x ≤ 1 / 100 := by dsimp [x]; linarith only [ht]
  have hx₂ := pow_le_pow_left₀ hx₀ hx 2
  have hs : 99 / 100 * x ≤ Real.sin x := by
    linarith only [Real.sin_ge_sub_cube hx₀, mul_le_mul_of_nonneg_right hx₂ hx₀, hx₀]
  have hs₂ := pow_le_pow_left₀ (by positivity : 0 ≤ 99 / 100 * x) hs 2
  have hhalf : 2 * x = |t| := by dsimp [x]; ring
  have hc := Real.cos_two_mul_eq_one_sub x
  rw [hhalf, Real.cos_abs] at hc
  have ht₂ : (2 * x)^2 = t^2 := by rw [hhalf, sq_abs]
  linarith only [hs₂, hc, ht₂, sq_nonneg x]

theorem radial_gap (s : Seed) {p q : Occ} (hp : HasDigits p) (hq : HasDigits q)
    (hside : rich p.1 = rich q.1) (hlabel : p.1 ≠ q.1) :
    s.rad q.1 * Real.cos (q.2 - p.2) < s.rad p.1 := by
  obtain ⟨h, higher, hsep⟩ := PhaseGapData.separation_index hp hq hside hlabel
  have hr := PhaseGapData.radius_close s hside higher
  rw [abs_sub_comm] at hr
  have ht : |q.2 - p.2| ≤ 2 / 100 := calc
    _ ≤ |q.2| + |p.2| := abs_sub _ _
    _ ≤ _ := by linarith only [angle_small hp, angle_small hq]
  have hs : (94 / 100 * (u * (z h : ℝ)))^2 ≤ (q.2 - p.2)^2 := by
    rw [← sq_abs (q.2 - p.2)]
    have hu : 0 < u := by unfold u; positivity
    exact pow_le_pow_left₀ (by positivity) hsep.le 2
  have hc : 6 / 25 * (49 / 100 * (q.2 - p.2)^2) ≤
      s.rad q.1 * (1 - Real.cos (q.2 - p.2)) :=
    mul_le_mul (s.rad_gt q.1).le (cos_drop ht) (by positivity) (by linarith only [s.rad_gt q.1])
  -- (6/25)(49/100)(94/100)^2 > 1/10.
  have hbudget : 1 / 10 * (u * (z h : ℝ))^2 ≤ 6 / 25 * (49 / 100 * (q.2 - p.2)^2) := by
    linarith only [hs, sq_nonneg (u * (z h : ℝ))]
  linarith only [le_abs_self (s.rad q.1 - s.rad p.1), hr, hbudget, hc]

end Erdos97.Counter
