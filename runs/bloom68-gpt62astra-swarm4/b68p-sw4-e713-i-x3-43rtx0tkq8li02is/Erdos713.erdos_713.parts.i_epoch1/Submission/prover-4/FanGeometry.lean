import Submission.FanDefs

/-! # Affine joins of the split complete quadrangle in characteristic two -/

namespace Erdos713.Fan

/-- Affine incidence, with line coordinates (slope, negative intercept). -/
def Inc {K : Type*} [Field K] (p l : K × K) : Prop := p.2 + l.2 = p.1 * l.1

variable {K : Type*} [Field K]

private theorem ordinate_sub {a b l : K × K} (ha : Inc a l) (hb : Inc b l) :
    a.2 - b.2 = (a.1 - b.1) * l.1 := by
  unfold Inc at ha hb
  linear_combination ha - hb

private theorem abscissa_ne {a b l : K × K} (hab : a ≠ b) (ha : Inc a l) (hb : Inc b l) :
    a.1 ≠ b.1 := by
  intro h
  apply hab
  apply Prod.ext h
  apply sub_eq_zero.mp
  simpa [h] using ordinate_sub ha hb

/-- Two distinct points have at most one affine join. -/
theorem join_unique {a b l l' : K × K} (hab : a ≠ b) (h1 : Inc a l) (h2 : Inc b l)
    (h3 : Inc a l') (h4 : Inc b l') : l = l' := by
  have hx := sub_ne_zero.mpr (abscissa_ne hab h1 h2)
  have hm := mul_left_cancel₀ hx ((ordinate_sub h1 h2).symm.trans (ordinate_sub h3 h4))
  exact Prod.ext hm (add_left_cancel (h1.trans ((congrArg (a.1 * ·) hm).trans h3.symm)))

/-- Twice the signed area of the triangle. Unlike an affine join, this determinant
also makes sense for vertical lines and coinciding points. -/
private def area (z a b : K × K) : K :=
  (a.1 - z.1) * (b.2 - z.2) - (b.1 - z.1) * (a.2 - z.2)

private theorem area_zero {z a b l : K × K} (hz : Inc z l) (ha : Inc a l) (hb : Inc b l) :
    area z a b = 0 := by
  rw [area, ordinate_sub hb hz, ordinate_sub ha hz]
  ring

private theorem inc_of_area_zero {z a b l : K × K} (haz : a ≠ z) (ha : Inc a l)
    (hz : Inc z l) (h : area z a b = 0) : Inc b l := by
  have hx := sub_ne_zero.mpr (abscissa_ne haz ha hz)
  rw [area, ordinate_sub ha hz] at h
  have h' : (a.1 - z.1) * (b.2 - z.2 - (b.1 - z.1) * l.1) = 0 := by
    linear_combination h
  have he := (mul_eq_zero.mp h').resolve_left hx
  unfold Inc at hz ⊢
  linear_combination he + hz

/-- Normalize the determinant using the abscissas relative to `o`. Here `z`, `a`, `b`
lie on three lines through `o` of slopes `t`, `r`, `s`. We do not divide by the
abscissa of `z`, or by a difference of slopes. -/
private theorem normalized_area {o z a b : K × K} {t r s : K}
    (ha : a.1 - o.1 ≠ 0) (hb : b.1 - o.1 ≠ 0)
    (hz' : z.2 - o.2 = (z.1 - o.1) * t)
    (ha' : a.2 - o.2 = (a.1 - o.1) * r) (hb' : b.2 - o.2 = (b.1 - o.1) * s) :
    area z a b = 0 ↔ s - r + (z.1 - o.1) * ((r - t) / (b.1 - o.1) - (s - t) / (a.1 - o.1)) = 0 := by
  have hya : a.2 - z.2 = (a.1 - o.1) * r - (z.1 - o.1) * t := by linear_combination ha' - hz'
  have hyb : b.2 - z.2 = (b.1 - o.1) * s - (z.1 - o.1) * t := by linear_combination hb' - hz'
  have h : area z a b = (a.1 - o.1) * (b.1 - o.1) *
      (s - r + (z.1 - o.1) * ((r - t) / (b.1 - o.1) - (s - t) / (a.1 - o.1))) := by
    rw [area, hya, hyb]
    field_simp
    ring
  simp only [h, mul_eq_zero, ha, hb, false_or]

/-- The three opposite-side intersections have determinant zero, without any
noncollinearity assumption on the four corners. -/
private theorem diagonal_area [CharP K 2] (p : Row → K × K) (w : K × K) (l : Line → K × K)
    (hr : Function.Injective p) (hi : ∀ i j, rowInc i j = true → Inc (p i) (l j))
    (hw : ∀ j, hasW j = true → Inc w (l j)) : area w (p .b) (p .c) = 0 := by
  let dx (z : K × K) := z.1 - (p .u).1
  let t := (l .uvw).1
  let r := (l .uab).1
  let s := (l .ucd).1
  let f (i : Row) := (r - t) / dx (p i)
  let g (i : Row) := (s - t) / dx (p i)
  have dx_ne {i : Row} {j : Line} (hne : i ≠ .u) (hij : rowInc i j = true)
      (huj : rowInc .u j = true) : dx (p i) ≠ 0 :=
    sub_ne_zero.mpr (abscissa_ne (hr.ne hne) (hi i j hij) (hi .u j huj))
  have eqv {i k : Row} {z : K × K} (hni : i ≠ .u) (hnk : k ≠ .u)
      (hi' : rowInc i .uab = true) (hk' : rowInc k .ucd = true) (hz : Inc z (l .uvw)) :
      area z (p i) (p k) = 0 ↔ s - r + dx z * (f k - g i) = 0 :=
    normalized_area (dx_ne hni hi' rfl) (dx_ne hnk hk' rfl)
      (ordinate_sub hz (hi .u .uvw rfl)) (ordinate_sub (hi i .uab hi') (hi .u .uab rfl))
      (ordinate_sub (hi k .ucd hk') (hi .u .ucd rfl))
  have hAC := (eqv (i := .a) (k := .c) (by decide) (by decide) rfl rfl (hi .v .uvw rfl)).mp
    (area_zero (hi .v .vac rfl) (hi .a .vac rfl) (hi .c .vac rfl))
  have hBD := (eqv (i := .b) (k := .d) (by decide) (by decide) rfl rfl (hi .v .uvw rfl)).mp
    (area_zero (hi .v .vbd rfl) (hi .b .vbd rfl) (hi .d .vbd rfl))
  have hAD := (eqv (i := .a) (k := .d) (by decide) (by decide) rfl rfl (hw .uvw rfl)).mp
    (area_zero (hw .wad rfl) (hi .a .wad rfl) (hi .d .wad rfl))
  -- Comparing AC with BD cancels the nonzero abscissa of v. In characteristic
  -- two we can then interchange A and B, giving the comparison of BC with AD.
  have h := mul_left_cancel₀ (dx_ne (i := .v) (j := .uvw) (by decide) rfl rfl)
    (add_left_cancel (hAC.trans hBD.symm))
  have hswap : f .c - g .b = f .d - g .a := by
    linear_combination h + (g .a - g .b) * (CharTwo.two_eq_zero (R := K))
  apply (eqv (i := .b) (k := .c) (by decide) (by decide) rfl rfl (hw .uvw rfl)).mpr
  rwa [hswap]

/-- Two distinct w-guards, neither coinciding with w, whose joins to w must agree. -/
theorem collinear_guard {K : Type*} [Field K] [CharP K 2] (p : Row → K × K) (w : K × K)
    (l : Line → K × K) (hr : Function.Injective p)
    (hi : ∀ i j, rowInc i j = true → Inc (p i) (l j))
    (hw : ∀ j, hasW j = true → Inc w (l j)) :
    ∃ i j : Row, i ≠ j ∧ isGuard i .w = true ∧ isGuard j .w = true ∧ w ≠ p i ∧ w ≠ p j ∧
      ∀ l₁ l₂ : K × K, Inc (p i) l₁ → Inc w l₁ → Inc (p j) l₂ → Inc w l₂ → l₁ = l₂ := by
  suffices ∃ i j : Row, i ≠ j ∧ isGuard i .w = true ∧ isGuard j .w = true ∧
      w ≠ p i ∧ w ≠ p j ∧ area w (p i) (p j) = 0 by
    obtain ⟨i, j, hij, hgi, hgj, hwi, hwj, h⟩ := this
    refine ⟨i, j, hij, hgi, hgj, hwi, hwj, ?_⟩
    intro l₁ l₂ hi₁ hw₁ hj₂ hw₂
    exact join_unique hwj hw₁ (inc_of_area_zero hwi.symm hi₁ hw₁ h) hw₂ hj₂
  have hu := hi .u .uvw rfl
  have hv := hi .v .uvw rfl
  have hw' := hw .uvw rfl
  -- If two points of a triple already lie on uvw, so does the third point.
  have close (i j k : Row) (m : Line) (hne : i ≠ j)
      (him : rowInc i m = true) (hjm : rowInc j m = true) (hkm : rowInc k m = true)
      (hi' : Inc (p i) (l .uvw)) (hj' : Inc (p j) (l .uvw)) : Inc (p k) (l .uvw) := by
    rw [join_unique (hr.ne hne) hi' hj' (hi i m him) (hi j m hjm)]
    exact hi k m hkm
  by_cases hb : w = p .b
  · subst w
    have ha := close .u .b .a .uab (by decide) rfl rfl rfl hu hw'
    have hc := close .v .a .c .vac (by decide) rfl rfl rfl hv ha
    exact ⟨.u, .c, by decide, rfl, rfl, hr.ne (by decide), hr.ne (by decide), area_zero hw' hu hc⟩
  by_cases hc : w = p .c
  · subst w
    have hd := close .u .c .d .ucd (by decide) rfl rfl rfl hu hw'
    have hb' := close .v .d .b .vbd (by decide) rfl rfl rfl hv hd
    exact ⟨.u, .b, by decide, rfl, rfl, hr.ne (by decide), hb, area_zero hw' hu hb'⟩
  exact ⟨.b, .c, by decide, rfl, rfl, hb, hc, diagonal_area p w l hr hi hw⟩

end Erdos713.Fan

