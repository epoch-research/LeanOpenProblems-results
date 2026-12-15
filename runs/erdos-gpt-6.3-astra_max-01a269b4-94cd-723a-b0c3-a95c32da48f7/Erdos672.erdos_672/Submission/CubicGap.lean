import Submission.NineRank

/-! Points on `X³ + 2Y³ = 3Z³` of comparable heights. -/

namespace Erdos672.Cubic

open Nine

variable {X Y Z U V W : ℤ}

structure Triple (X Y Z : ℤ) : Prop where
  eq : X^3 + 2*Y^3 = 3*Z^3
  pos : 0 < Z
  ne : Y ≠ 0
  co : IsCoprime (2*X*Y) Z

def weight (X Y Z : ℤ) := max |2*X*Y| (3*Z^2)

private theorem maps (h : Triple X Y Z) :
    ∃ a b : ℚ, ∃ he : b^2 = a^3+9, (∃ m : ℤ, pt a b he = m • G) ∧
      H (pt a b he) = weight X Y Z ∧ (a.den:ℤ) = Z^2 := by
  let A := -(2*X*Y)
  let B := X^3-2*Y^3
  have hb : B^2 = A^3+9*Z^6 := by
    unfold A B
    linear_combination (X^3+2*Y^3+3*Z^3)*h.eq
  have hz := h.pos
  let a := (A:ℚ)/Z^2
  let b := (B:ℚ)/Z^3
  have he : b^2 = a^3+9 := by
    unfold b a; field_simp
    exact_mod_cast hb.trans (by rw [mul_comm 9])
  have hd : b-3 = -4*((Y:ℚ)/Z)^3 := by
    unfold b; field_simp
    have hc : (B:ℚ)-3*Z^3 = -4*Y^3 := by
      exact_mod_cast (show B-3*Z^3 = -4*Y^3 by unfold B; linear_combination h.eq)
    linarith
  obtain ⟨ha,hz'⟩ := reduce_frac (x := a) (A := A) (B := Z^2)
    (by unfold a; push_cast; rfl) (by positivity) h.co.neg_left.pow_right
  refine ⟨a,b,he,multiple he hd (div_ne_zero (by exact_mod_cast h.ne) (by positivity)), ?_, hz'⟩
  rw [H_pt, ht, ha, hz', show A = -(2*X*Y) from rfl, abs_neg]
  rfl

/-- A factor of three gap for this diagonal cubic. -/
theorem cubic_gap (h : Triple X Y Z) (h' : Triple U V W)
    (hl : weight X Y Z < 3 * weight U V W) (hr : weight U V W < 3 * weight X Y Z) : Z = W := by
  obtain ⟨a,b,he,hp,hH,hD⟩ := maps h
  obtain ⟨u,v,hf,hq,hH',hD'⟩ := maps h'
  rw [← hH, ← hH'] at hl hr
  have ha := (pt_x (h := he) (h' := hf)).mpr (gap hp hq hl hr)
  rw [ha] at hD
  nlinarith [h.pos, h'.pos]

theorem weight_gap {M : ℤ} (h : Triple X Y Z) (h' : Triple U V W)
    (h1 : M < 27 * weight X Y Z ^ 3) (h2 : weight X Y Z ^ 3 ≤ M)
    (h3 : M < 27 * weight U V W ^ 3) (h4 : weight U V W ^ 3 ≤ M) : Z = W := by
  have hp : 0 ≤ weight X Y Z := (abs_nonneg _).trans (le_max_left ..)
  have hp' : 0 ≤ weight U V W := (abs_nonneg _).trans (le_max_left ..)
  apply cubic_gap h h'
  · by_contra! hu; linarith [pow_le_pow_left₀ (by positivity) hu 3]
  · by_contra! hu; linarith [pow_le_pow_left₀ (by positivity) hu 3]

theorem weight_cube (X Y Z : ℤ) : weight X Y Z ^ 3 = max (8*|X^3*Y^3|) (27*(Z^3)^2) := by
  have he : |2*X*Y|^3 = 8*|X^3*Y^3| := by
    rw [← abs_pow, mul_pow, mul_pow, mul_assoc, abs_mul, abs_of_pos (by decide : (0:ℤ) < 2^3)]
    rfl
  have hf : (3*Z^2)^3 = 27*(Z^3)^2 := by ring
  unfold weight
  rw [← he, ← hf]
  rcases le_total |2*X*Y| (3*Z^2) with h|h
  · rw [max_eq_right h, max_eq_right (pow_le_pow_left₀ (abs_nonneg _) h 3)]
  · rw [max_eq_left h, max_eq_left (pow_le_pow_left₀ (by positivity) h 3)]

end Erdos672.Cubic
