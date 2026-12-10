import Submission.ShadowPattern

/-! Affine plane calculation for the diagonal points of a quadrangle. The side
lines need not be given by slopes, and opposite side lines may coincide. -/

namespace Shadow713.HighPlane

variable {K : Type*} [Field K]

/-- Twice the oriented area, usable also in characteristic two. -/
def area (a b c : K × K) : K :=
  (b.1 - a.1) * (c.2 - a.2) - (c.1 - a.1) * (b.2 - a.2)

/-- An affine linear form; no restriction on the direction of its zero line. -/
structure Form (K : Type*) where
  u : K
  v : K
  k : K

def Form.eval (f : Form K) (p : K × K) : K := f.u * p.1 + f.v * p.2 + f.k

/-- Three zeros of a nonconstant affine form are collinear. -/
theorem area_zero_of_eval {a b c : K × K} {f : Form K} (hf : f.u ≠ 0 ∨ f.v ≠ 0)
    (ha : f.eval a = 0) (hb : f.eval b = 0) (hc : f.eval c = 0) : area a b c = 0 := by
  unfold Form.eval at ha hb hc
  rcases hf with hu | hv
  · apply (mul_eq_zero.mp (show f.u * area a b c = 0 by
      unfold area
      linear_combination (c.2 - a.2) * (hb - ha) - (b.2 - a.2) * (hc - ha))).resolve_left hu
  · apply (mul_eq_zero.mp (show f.v * area a b c = 0 by
      unfold area
      linear_combination (b.1 - a.1) * (hc - ha) - (c.1 - a.1) * (hb - ha))).resolve_left hv

private def lerp (a b : K × K) (s : K) : K × K :=
  (a.1 + s * (b.1 - a.1), a.2 + s * (b.2 - a.2))

private theorem exists_lerp {a b p : K × K} (hab : a ≠ b) (h : area a b p = 0) :
    ∃ s, p = lerp a b s := by
  unfold area at h
  by_cases hx : b.1 - a.1 = 0
  · have hy : b.2 - a.2 ≠ 0 := fun hy ↦ hab (Prod.ext (sub_eq_zero.mp hx).symm (sub_eq_zero.mp hy).symm)
    refine ⟨(p.2 - a.2) / (b.2 - a.2), Prod.ext ?_ ?_⟩
    · change p.1 = a.1 + _ * (b.1 - a.1)
      rw [hx, mul_zero, add_zero]
      rw [hx, zero_mul, zero_sub, neg_eq_zero] at h
      exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hy)
    · change p.2 = a.2 + _ / _ * _
      rw [div_mul_cancel₀ _ hy]; abel
  · refine ⟨(p.1 - a.1) / (b.1 - a.1), Prod.ext ?_ ?_⟩
    · change p.1 = a.1 + _ / _ * _
      rw [div_mul_cancel₀ _ hx]; abel
    · change p.2 = a.2 + _ / _ * _
      field_simp [hx]
      linear_combination h

private theorem area_lerp (a b c d : K × K) (s : K) :
    area a b (lerp c d s) = area a b c + s * (area a b d - area a b c) := by
  unfold area lerp; ring

private theorem eval_lerp (f : Form K) (c d : K × K) (s : K) :
    f.eval (lerp c d s) = f.eval c + s * (f.eval d - f.eval c) := by
  unfold Form.eval lerp; ring

private theorem area_swap [CharP K 2] (a b c : K × K) : area a b c = area a c b := by
  simp only [area, CharTwo.sub_eq_add]; ring

/-- A cleared-denominator evaluation at the meet of two sides. -/
private theorem meet_eval (f : Form K) {a b c d u : K × K} (hcd : c ≠ d)
    (habu : area a b u = 0) (hcdu : area c d u = 0) :
    area a b c * f.eval d - area a b d * f.eval c =
      (area a b c - area a b d) * f.eval u := by
  obtain ⟨s, rfl⟩ := exists_lerp hcd hcdu
  rw [area_lerp] at habu
  rw [eval_lerp]
  linear_combination (f.eval d - f.eval c) * habu

private theorem vanish_on_carrier (f : Form K) {a d u v w : K × K} (had : a ≠ d) (huv : u ≠ v)
    (hu : area a d u = 0) (hv : area a d v = 0) (hw : area a d w = 0)
    (hfu : f.eval u = 0) (hfv : f.eval v = 0) : f.eval w = 0 := by
  obtain ⟨s, hs⟩ := exists_lerp had hu
  obtain ⟨t, ht⟩ := exists_lerp had hv
  obtain ⟨r, hr⟩ := exists_lerp had hw
  have hst : s ≠ t := by rintro rfl; exact huv (hs.trans ht.symm)
  rw [hs, eval_lerp] at hfu
  rw [ht, eval_lerp] at hfv
  have hflat := (mul_eq_zero.mp (show (s - t) * (f.eval d - f.eval a) = 0 by
    linear_combination hfu - hfv)).resolve_left (sub_ne_zero.mpr hst)
  simpa [hr, eval_lerp, hflat] using (show f.eval a = 0 by simpa [hflat] using hfu)

/-- With the six side triples collinear, any affine linear form vanishing at
both of the first two diagonal entries also vanishes at the third. -/
theorem diagonal [CharP K 2] (P : Fin 7 → K × K) (hP : Function.Injective P)
    (sides : ∀ j : Fin 6,
      area (P (rows j.castSucc 0)) (P (rows j.castSucc 1)) (P (rows j.castSucc 2)) = 0)
    (f : Form K) (hfu : f.eval (P 4) = 0) (hfv : f.eval (P 5) = 0) : f.eval (P 6) = 0 := by
  have hu := meet_eval f (a := P 0) (b := P 1) (c := P 2) (d := P 3)
    (u := P 4) (hP.ne (by decide)) (sides 0) (sides 1)
  have hv := meet_eval f (a := P 0) (b := P 2) (c := P 1) (d := P 3)
    (u := P 5) (hP.ne (by decide)) (sides 2) (sides 3)
  have hw := meet_eval f (a := P 0) (b := P 3) (c := P 1) (d := P 2)
    (u := P 6) (hP.ne (by decide)) (sides 4) (sides 5)
  rw [hfu, mul_zero, sub_eq_zero] at hu
  rw [hfv, mul_zero, sub_eq_zero, area_swap (P 0) (P 2) (P 1)] at hv
  have heq : area (P 0) (P 3) (P 1) * f.eval (P 2) = area (P 0) (P 3) (P 2) * f.eval (P 1) := by
    rw [area_swap (P 0) (P 3) (P 1), area_swap (P 0) (P 3) (P 2)]
    exact hu.symm.trans hv
  rw [heq, sub_self] at hw
  rcases mul_eq_zero.mp hw.symm with hdeg | hlast
  · -- The coefficient vanished. The whole quadrangle is on the carrier AD.
    have he := sub_eq_zero.mp hdeg
    obtain ⟨s, hs⟩ := exists_lerp (p := P 6) (hP.ne (by decide) : P 1 ≠ P 2) (sides 5 : area _ _ (P 6) = 0)
    have hw' : area (P 0) (P 3) (P 6) = 0 := sides 4
    have hb := hw'
    rw [hs, area_lerp, ← he, sub_self, mul_zero, add_zero] at hb
    have hc := he.symm.trans hb
    have ha : area (P 0) (P 3) (P 0) = 0 := by simp [area]
    apply vanish_on_carrier f (hP.ne (by decide) : P 0 ≠ P 3) (hP.ne (by decide) : P 4 ≠ P 5) _ _ hw' hfu hfv
    · obtain ⟨r, hr⟩ := exists_lerp (p := P 4) (hP.ne (by decide) : P 0 ≠ P 1) (sides 0 : area _ _ (P 4) = 0)
      simp [hr, area_lerp, ha, hb]
    · obtain ⟨r, hr⟩ := exists_lerp (p := P 5) (hP.ne (by decide) : P 0 ≠ P 2) (sides 2 : area _ _ (P 5) = 0)
      simp [hr, area_lerp, ha, hc]
  · exact hlast

end Shadow713.HighPlane
