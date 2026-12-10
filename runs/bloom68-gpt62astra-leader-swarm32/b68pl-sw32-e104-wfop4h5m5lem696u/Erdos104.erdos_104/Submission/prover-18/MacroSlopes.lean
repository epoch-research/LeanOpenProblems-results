import Submission.FixedSpokes

/-! # Prefix secants at singular circle charts -/

namespace Erdos104.MacroSlopes
open FixedSpokes PolarIntersection StrictSpokes

variable {F Γ : Type*} [Field F] [LinearOrderedCommGroupWithZero Γ] (v : Valuation F Γ)

theorem hit_symm {a p : F×F} (h : Hit a p) : Hit p a := by
  unfold Hit at *
  linear_combination h

include v in
theorem hit_coords_ne {a p q : F×F} (hp : Hit a p) (hq : Hit a q) (h : p≠q) : p.1≠q.1 ∧ p.2≠q.2 := by
  constructor
  · intro hx
    have hh := hit_secant_y v hp hq
    rw [hx,sub_self,map_zero,zero_div] at hh
    exact h (Prod.ext hx (sub_eq_zero.mp (v.zero_iff.mp hh)))
  · intro hy
    have hh := hit_secant_x v hp hq
    rw [hy,sub_self,map_zero,zero_div] at hh
    exact h (Prod.ext (sub_eq_zero.mp (v.zero_iff.mp hh)) hy)

theorem direction_identity {a p q : F×F} (hp : Hit a p) (hq : Hit a q) :
    v (p.2-q.2) * (radius v a p * radius v a q) = v (p.1-q.1) :=
  (eq_div_iff (mul_ne_zero (radius_pos v hp).ne' (radius_pos v hq).ne')).mp (hit_secant_y v hp hq)

theorem vertical {a p q : F×F} (hp : Hit a p) (hq : Hit a q) (hne : p≠q)
    (h1 : radius v a p<1) (h2 : radius v a q<1) : v (p.1-q.1)<v (p.2-q.2) := by
  have hh := mul_lt_one_of_nonneg_of_lt_one_left zero_le h1 h2.le
  have h0 : 0<v (p.2-q.2) := v.pos_iff.mpr (sub_ne_zero.mpr (hit_coords_ne v hp hq hne).2)
  rw [←direction_identity v hp hq]
  exact (mul_lt_mul_of_pos_left hh h0).trans_eq (mul_one _)

theorem horizontal {a p q : F×F} (hp : Hit a p) (hq : Hit a q) (hne : p≠q)
    (h1 : 1<radius v a p) (h2 : 1<radius v a q) : v (p.2-q.2)<v (p.1-q.1) := by
  have hh := one_lt_mul h1.le h2
  have h0 : 0<v (p.2-q.2) := v.pos_iff.mpr (sub_ne_zero.mpr (hit_coords_ne v hp hq hne).2)
  rw [←direction_identity v hp hq]
  exact (mul_one _).symm.trans_lt (mul_lt_mul_of_pos_left hh h0)

noncomputable def lift (t:Residue v) : v.integer := Classical.choose (IsLocalRing.residue_surjective t)

theorem lift_red (t:Residue v) : red v (lift v t:F)=t := (red_lift v _).trans (Classical.choose_spec (IsLocalRing.residue_surjective t))

def slope {k : Type*} [Field k] (z x:k) := - ((z-x)^2)⁻¹

theorem slope_eq_iff {k : Type*} [Field k] {b c x:k} :
    slope b x=slope c x ↔ b=c ∨ b+c=2*x := by
  simp only [slope,neg_inj,inv_inj,sq_eq_sq_iff_eq_or_eq_neg,sub_left_inj]
  constructor
  · rintro (h|h)
    · exact Or.inl h
    · right; linear_combination h
  · rintro (h|h)
    · exact Or.inl h
    · right; linear_combination h

/-- At a fixed residue abscissa, every secant of a medium site through two
integral centers has the same residue direction, independent of the pair. -/
theorem medium {a p q : F×F} (ha : Integral v a) (hp' : Integral v p) (hq' : Integral v q)
    (hp : Hit a p) (hq : Hit a q) {X:Residue v} (hX : red v p.1=X) (hX' : red v q.1=X) :
    ∃ g:F, p.2-q.2=g*(p.1-q.1) ∧ v g=1 ∧ red v g=slope (red v a.1) X := by
  obtain ⟨g,hg,h1,h2⟩ := common_secant v hp' hq' ha (hit_symm hp) (hit_symm hq)
  refine ⟨g,hg,h1,?_⟩
  rw [h2,hX,hX',slope,←pow_two,sub_sq_comm]

/-- First-difference form convenient for repeated prefix splits: the same
ambient coefficient (chosen only from the site and fixed `X`) works at
arbitrarily small distances between the two centers. -/
theorem medium_tilt {a p q : F×F} (ha : Integral v a) (hp' : Integral v p) (hq' : Integral v q)
    (hp : Hit a p) (hq : Hit a q) (hne : p≠q) {X:Residue v} (hX : red v p.1=X) (hX' : red v q.1=X) :
    v ((p.2-q.2)-(lift v (slope (red v a.1) X):F)*(p.1-q.1)) < v (p.1-q.1) := by
  obtain ⟨g,hg,h1,h2⟩ := medium v ha hp' hq' hp hq hX hX'
  let z := lift v (slope (red v a.1) X)
  have hs : v (g-(z:F))<1 := (red_eq_iff v h1.le z.2).mp (h2.trans (lift_red v _).symm)
  have h0 := v.pos_iff.mpr (sub_ne_zero.mpr (hit_coords_ne v hp hq hne).1)
  rw [hg,←sub_mul,v.map_mul]; exact (mul_lt_mul_of_pos_right hs h0).trans_eq (one_mul _)

end Erdos104.MacroSlopes
