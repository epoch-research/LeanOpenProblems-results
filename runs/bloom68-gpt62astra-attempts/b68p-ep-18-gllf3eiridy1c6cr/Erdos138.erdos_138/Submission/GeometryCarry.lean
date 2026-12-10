import Submission.Interfaces

/-! # Lockstep for pairs of congruent quotient coordinates -/

namespace VDW.DigitGeometry

/-- The displacement of the quotient coordinate `n ↦ n / m` over `h` steps. -/
def gap (a d h m : ℤ) : ℤ := (a + h * d) / m - a / m

private theorem gap_error {a d h m : ℤ} (hm : 0 < m) :
    -m < gap a d h m * m - h * d ∧ gap a d h m * m - h * d < m := by
  have h₀ := (Int.ediv_eq_iff_of_pos (x := a) hm).mp rfl
  have h₁ := (Int.ediv_eq_iff_of_pos (x := a + h * d) hm).mp rfl
  unfold gap
  rw [sub_mul]
  omega

private theorem dvd_gap {a d g m q : ℤ} (h : (a + g * d) / m % q = a / m % q) :
    q ∣ gap a d g m := by
  unfold gap
  rw [Int.dvd_iff_emod_eq_zero, Int.sub_emod, h, sub_self, Int.zero_emod]

/-- Equal coarse labels within each of two pairs force exactly equal
quotient displacement per unit time (in cross-multiplied form). -/
theorem lockstep {a b d h g m q : ℤ} (hm : 0 < m) (hh : 0 < h) (hg : 0 < g)
    (hq : h + g ≤ q)
    (ha : (a + h * d) / m % q = a / m % q)
    (hb : (b + g * d) / m % q = b / m % q) :
    g * gap a d h m = h * gap b d g m := by
  have hqa := dvd_gap ha
  have hqb := dvd_gap hb
  let det := g * gap a d h m - h * gap b d g m
  have hd : q ∣ det := dvd_sub (dvd_mul_of_dvd_right hqa g) (dvd_mul_of_dvd_right hqb h)
  obtain ⟨ha₁, ha₂⟩ := gap_error (a := a) (d := d) (h := h) hm
  obtain ⟨hb₁, hb₂⟩ := gap_error (a := b) (d := d) (h := g) hm
  have hl : -(h + g) < det := by
    apply (Int.mul_lt_mul_right hm).mp
    dsimp [det]
    linarith only [mul_lt_mul_of_pos_left ha₁ hg, mul_lt_mul_of_pos_left hb₂ hh]
  have hr : det < h + g := by
    apply (Int.mul_lt_mul_right hm).mp
    dsimp [det]
    linarith only [mul_lt_mul_of_pos_left ha₂ hg, mul_lt_mul_of_pos_left hb₁ hh]
  apply sub_eq_zero.mp
  change det = 0
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd
  omega

end VDW.DigitGeometry
