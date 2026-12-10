import Submission.TorusGeomDefs

/-! # Lifts of a torus progression after integer scaling -/

namespace Torus138

variable {D k Q : ℕ} {u β : Fin D → ℝ}

/-- The scaled slope after removing the rational drift certified by `c`. -/
noncomputable def GapCert.gamma (c : GapCert (k := k) Q u β) (q : ℕ) (i : Fin D) : ℝ :=
  (q : ℝ) * (β i - (c.z i : ℝ) / c.h)

/-- The initial phase of the scaled lift in the standard box. -/
noncomputable def trY0 (q : ℕ) (u : Fin D → ℝ) (i : Fin D) : ℝ :=
  Int.fract ((q : ℝ) * u i)

/-- On a repeated `Q`-cell the scaled lifts have the certified affine difference. -/
theorem GapCert.affineY (c : GapCert (k := k) Q u β) {q : ℕ} (hqQ : q ∣ Q) (hQ : 0 < Q)
    (s t : Fin k) (hm : trM Q u β s = trM Q u β t) :
    ∀ i, trY q u β t i - trY q u β s i = ((t.val : ℝ) - (s.val : ℝ)) * c.gamma q i := by
  obtain ⟨b, hQb⟩ := hqQ
  have hb : b ≠ 0 := by
    intro hb
    simp [hQb, hb] at hQ
  have floor_q (v : Fin k) (i : Fin D) :
      ⌊(q : ℝ) * trX u β v i⌋ = trM Q u β v i / (b : ℤ) := by
    rw [trM, hQb, Nat.cast_mul, mul_right_comm (q : ℝ) (b : ℝ),
      Int.mul_natCast_floor_div_cancel hb]
  intro i
  calc
    trY q u β t i - trY q u β s i = (q : ℝ) * (trX u β t i - trX u β s i) := by
      simp only [trY, Int.fract, floor_q, hm, sub_sub_sub_cancel_right, mul_sub]
    _ = _ := by
      rw [c.affineX s t hm i, GapCert.gamma]
      ring

/-- If the certified denominator divides `q`, the discarded drift is integral,
so the scaled lift is the fractional part of a single affine track. -/
theorem GapCert.fractY (c : GapCert (k := k) Q u β) {q : ℕ} (hdvd : c.h ∣ q)
    (t : Fin k) (i : Fin D) :
    trY q u β t i = Int.fract (trY0 q u i + (t.val : ℝ) * c.gamma q i) := by
  obtain ⟨b, hqb⟩ := hdvd
  have hh : (c.h : ℝ) ≠ 0 := by exact_mod_cast c.h_pos.ne'
  apply Int.fract_eq_fract.mpr
  -- The floors account for the two inner fractional parts; `t * b * z` is the drift.
  refine ⟨⌊(q : ℝ) * u i⌋ - (q : ℤ) * ⌊u i + (t.val : ℝ) * β i⌋ +
    (t.val : ℤ) * b * c.z i, ?_⟩
  simp only [trX, trY0, GapCert.gamma, Int.fract, Int.cast_add, Int.cast_sub,
    Int.cast_mul, Int.cast_natCast, hqb, Nat.cast_mul]
  field_simp [hh]
  ring

end Torus138
