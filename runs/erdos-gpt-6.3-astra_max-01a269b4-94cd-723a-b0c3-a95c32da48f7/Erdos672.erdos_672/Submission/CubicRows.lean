import Submission.CubicGap

/-! Two applications of the height gap, and the remaining coefficient 3 case. -/

namespace Erdos672.Cubic

structure Row (A B C E : ℤ) : Prop where
  pos : 0 < A
  last : 0 < E
  rel : A+C = 2*B
  rel' : B+E = 2*C
  ne : A ≠ E
  ab : IsCoprime A B

variable {A B C E a b c e : ℤ}

namespace Row

variable (h : Row A B C E)
include h

theorem ce : IsCoprime C E := by
  obtain ⟨s,t,ht⟩ := h.ab
  refine ⟨3*s+2*t,-2*s-t, ?_⟩
  linear_combination ht - s*h.rel - (2*s+t)*h.rel'

theorem rev : Row E C B A :=
  ⟨h.last, h.pos, by linarith [h.rel'], by linarith [h.rel], h.ne.symm, h.ce.symm⟩

theorem ac : ∃ s t : ℤ, s*A + t*C = 2 := by
  obtain ⟨s,t,ht⟩ := h.ab
  exact ⟨2*s+t,t, by linear_combination 2*ht + t*h.rel⟩

theorem ae : ∃ s t : ℤ, s*A + t*E = 3 := by
  obtain ⟨s,t,ht⟩ := h.ab
  exact ⟨3*s+2*t,t, by linear_combination 3*ht + 2*t*h.rel + t*h.rel'⟩

theorem neq : B ≠ C := by intro he; apply h.ne; linarith [h.rel,h.rel']

theorem rel1 : 2*A+E = 3*B := by linarith [h.rel,h.rel']
theorem rel2 : A+2*E = 3*C := by linarith [h.rel,h.rel']

theorem ac_odd (ha : ¬2 ∣ A) : IsCoprime A C := by
  obtain ⟨s,t,ht⟩ := h.ac
  obtain ⟨l,r,hl⟩ := co_two ha
  exact ⟨l*s+r,l*t,by linear_combination l*ht + hl⟩

theorem odd_of_cubes (ha : A = a^3) (hc : C = c^3) : ¬2 ∣ a ∧ ¬2 ∣ c := by
  obtain ⟨s,t,ht⟩ := h.ac
  have he : 2 ∣ A → 2 ∣ C → False := by
    intro h1 h2
    rw [ha] at h1
    rw [hc] at h2
    have h3 : 8 ∣ A := ha.symm ▸ pow_dvd_pow_of_dvd (two_prime.dvd_of_dvd_pow h1) 3
    have h4 : 8 ∣ C := hc.symm ▸ pow_dvd_pow_of_dvd (two_prime.dvd_of_dvd_pow h2) 3
    have hd : (8:ℤ) ∣ 2 := ht ▸ dvd_add (dvd_mul_of_dvd_right h3 s) (dvd_mul_of_dvd_right h4 t)
    omega
  have hab := h.rel
  constructor
  · intro hh; have hd : 2 ∣ A := ha.symm ▸ dvd_pow hh (by decide : 3 ≠ 0); exact he hd (by omega)
  · intro hh; have hd : 2 ∣ C := hc.symm ▸ dvd_pow hh (by decide : 3 ≠ 0); exact he (by omega) hd

end Row

private theorem pure_low {x y z : ℤ} (hp : 0 < A) (hq : 0 < E) (hs : 2*A+E=3*z^3) :
    27*(A^2+E^2) < 27 * weight x y z ^ 3 := by
  rw [weight_cube]
  have ht : 2*A+E = 3*z^3 := hs
  nlinarith [le_max_right (8*|x^3*y^3|) (27*(z^3)^2),
    congrArg (fun n : ℤ => n^2) ht, mul_pos hp hq, sq_nonneg A, sq_nonneg E]

private theorem pure_high {x y z : ℤ} (hp : 0 < A) (hq : 0 < E)
    (hs : 2*A+E=3*z^3) (he : x^3*y^3 = A*E) : weight x y z ^ 3 ≤ 27*(A^2+E^2) := by
  rw [weight_cube, he, abs_of_pos (mul_pos hp hq)]
  apply max_le
  · nlinarith [sq_nonneg (A-E)]
  · nlinarith [congrArg (fun n : ℤ => n^2) hs, sq_nonneg (A-E)]

/-- Four positive cubes cannot be in nonconstant primitive arithmetic progression. -/
theorem pure (h : Row (a^3) (b^3) (c^3) (e^3))
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (he : 0 < e) : False := by
  obtain ⟨hoa,hoc⟩ := h.odd_of_cubes rfl rfl
  obtain ⟨hoe,hob⟩ := h.rev.odd_of_cubes rfl rfl
  have hac := (IsCoprime.pow_iff (by decide) (by decide)).mp
    (h.ac_odd (fun ht => hoa (two_prime.dvd_of_dvd_pow ht)))
  have heb := (IsCoprime.pow_iff (by decide) (by decide)).mp
    (h.rev.ac_odd (fun ht => hoe (two_prime.dvd_of_dvd_pow ht)))
  have hab := (IsCoprime.pow_iff (by decide) (by decide)).mp h.ab
  have hec := (IsCoprime.pow_iff (by decide) (by decide)).mp h.ce.symm
  have t1 : Triple e a b := ⟨by linarith [h.rel1], hb, ha.ne', ((co_two hob).mul_left heb).mul_left hab⟩
  have t2 : Triple a e c := ⟨h.rel2, hc, he.ne', ((co_two hoc).mul_left hac).mul_left hec⟩
  have ht : b = c := by
    apply weight_gap (M := 27*((a^3)^2+(e^3)^2)) t1 t2
    · exact pure_low h.pos h.last h.rel1
    · exact pure_high h.pos h.last h.rel1 (mul_comm ..)
    · rw [add_comm ((a^3)^2)]; exact pure_low h.last h.pos h.rev.rel1
    · rw [add_comm ((a^3)^2)]; exact pure_high h.last h.pos h.rev.rel1 (mul_comm ..)
  exact h.neq (by rw [ht])

/-- A signed cube relation forced by labels 3,2,1,36. -/
theorem threes (h : Row (3*a^3) (2*b^3) (c^3) (36*e^3)) (he : 0 < e) : False := by
  have ho : ¬2 ∣ 3*a^3 := fun hh => (by decide : ¬(2:ℤ) ∣ 1)
    (h.ab.isUnit_of_dvd' hh (dvd_mul_right _ _)).dvd
  have hac := (IsCoprime.pow_iff (by decide) (by decide)).mp (h.ac_odd ho).of_mul_left_right
  exact three_cubes (z := 2*e) hac.symm.neg_right (by positivity) (by linarith [h.rel2])

private theorem mix_bounds {u w : ℤ} (h : Row A B C E)
    (hu : 3*u = max (B*E) (A^2)) (hw : 4*w = max (8*B*C) (3*E^2)) :
    2*(A^2+E^2) < 27*u ∧ u ≤ 2*(A^2+E^2) ∧
    2*(A^2+E^2) < 27*w ∧ w ≤ 2*(A^2+E^2) := by
  have h1 := h.rel1
  have h2 := h.rel2
  have h5 := mul_pos h.pos h.last
  have h6 := sq_pos_of_ne_zero h.last.ne'
  have h7 := sq_pos_of_ne_zero h.pos.ne'
  have h8 := sq_nonneg (A-E)
  have h9 : 9*(B*C) = (2*A+E)*(A+2*E) := by rw [h1,h2]; ring
  have h10 : 3*(B*E) = (2*A+E)*E := by rw [h1]; ring
  rcases le_total (B*E) (A^2) with ha | ha <;>
    rcases le_total (8*B*C) (3*E^2) with hb | hb <;>
    simp only [max_eq_left, max_eq_right, ha, hb] at hu hw <;>
    refine ⟨?_,?_,?_,?_⟩ <;> linarith

/-- The two points contributed by the pattern `9,4,1,6` have comparable
heights and different reduced denominators. -/
theorem mixed (h : Row (9*a^3) (4*b^3) (c^3) (6*e^3))
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (he : 0 < e) : False := by
  have ha2 : ¬2 ∣ a := fun ht => (by decide : ¬(2:ℤ) ∣ 1)
    (h.ab.isUnit_of_dvd' (dvd_mul_of_dvd_right (dvd_pow ht (by decide : 3 ≠ 0)) _)
      (dvd_mul_of_dvd_left (by decide : (2:ℤ) ∣ 4) _)).dvd
  have he2 : ¬2 ∣ e := by
    intro ht
    obtain ⟨m,hm⟩ := ht
    obtain ⟨s,t,ht'⟩ := h.rev.ac
    have h4 : (4:ℤ) ∣ 2 := ⟨s*12*m^3+t*b^3, by rw [hm] at ht'; linarith⟩
    omega
  have hea : IsCoprime e a := by
    obtain ⟨s,t,ht⟩ := h.ae
    exact ⟨2*t*e^2,3*s*a^2, by linarith⟩
  have hab : IsCoprime a b := (IsCoprime.pow_iff (by decide : 0 < 3) (by decide : 0 < 3)).mp
    h.ab.of_mul_left_right.of_mul_right_right
  have hec : IsCoprime e c := (IsCoprime.pow_iff (by decide : 0 < 3) (by decide : 0 < 3)).mp
    h.ce.symm.of_mul_left_right
  have heb : IsCoprime e b := by
    obtain ⟨s,t,ht⟩ := h.rev.ac
    exact ⟨3*s*e^2,2*t*b^2, by linarith⟩
  have t1 : Triple (-e) b a := ⟨by linarith [h.rel1], ha, hb.ne',
    ((co_two ha2).mul_left hea.neg_left).mul_left hab.symm⟩
  have t2 : Triple c (-b) e := ⟨by linarith [h.rel'], he, neg_ne_zero.mpr hb.ne',
    ((co_two he2).mul_left hec.symm).mul_left heb.symm.neg_left⟩
  have h1 : 3 * weight (-e) b a ^ 3 = max (4*b^3*(6*e^3)) ((9*a^3)^2) := by
    rw [weight_cube, show (-e)^3 = -(e^3) by ring, neg_mul, abs_neg,
      abs_of_pos (by positivity : 0 < e^3*b^3), mul_max_of_nonneg _ _ (by decide : (0:ℤ) ≤ 3)]
    ring_nf
  have h2 : 4 * weight c (-b) e ^ 3 = max (8*(4*b^3)*c^3) (3*(6*e^3)^2) := by
    rw [weight_cube, show (-b)^3 = -(b^3) by ring, mul_neg, abs_neg,
      abs_of_pos (by positivity : 0 < c^3*b^3), mul_max_of_nonneg _ _ (by decide : (0:ℤ) ≤ 4)]
    ring_nf
  obtain ⟨hl,hu,hl',hu'⟩ := mix_bounds h h1 h2
  have h3 := weight_gap t1 t2 hl hu hl' hu'
  subst e
  have he := Int.isUnit_iff.mp (hea.isUnit_of_dvd (dvd_refl _))
  have ha1 : a = 1 := by omega
  have hc7 : c^3 = 7 := by have := h.rel2; rw [ha1] at this; linarith
  rcases le_or_gt c 1 with hl | hl
  · have := pow_le_pow_left₀ hc.le hl 3; linarith
  · have := pow_le_pow_left₀ (show (0:ℤ) ≤ 2 by decide) (show 2 ≤ c by omega) 3; linarith

end Erdos672.Cubic
