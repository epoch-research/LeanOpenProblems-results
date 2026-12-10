import Submission.WData

/-! # Checking an edge against an equation of `qsys`

We subtract the two squared coordinate differences (with weights `1` and `3`) from
one sparse quadratic row. When inserting a monomial into the row, `collect` treats
`xⱼ xₖ` and `xₖ xⱼ` alike. The checker only accepts if every residual coefficient is
zero. Its soundness holds at *any* real zero of the system.
-/

namespace E97Cert.EdgeCert

open QuadCert

/-- Accumulate the coefficient of an unordered quadratic monomial. -/
private def collect (c : ℚ) (j k : Fin 56) : Row 56 → Row 56
  | [] => [⟨c, j, k⟩]
  | t :: ts =>
    if (j = t.j ∧ k = t.k) ∨ (j = t.k ∧ k = t.j) then
      ⟨c + t.coeff, t.j, t.k⟩ :: ts
    else t :: collect c j k ts

private theorem bi_collect (u : V) (c : ℚ) (j k : Fin 56) (r : Row 56) :
    (collect c j k r).bi u u = (c : ℝ) * u j * u k + r.bi u u := by
  induction r with
  | nil => simp [collect, Row.bi]
  | cons t ts ih =>
    by_cases h : (j = t.j ∧ k = t.k) ∨ (j = t.k ∧ k = t.j)
    · simp only [collect, if_pos h, Row.bi, Rat.cast_add]
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> ring
    · simp only [collect, if_neg h, Row.bi, ih]
      ring

/-- Add `s * u j` times a sparse linear form to the accumulator. -/
private def addLinear (s : ℤ) (j : Fin 56) : LForm → Row 56 → Row 56
  | [], r => r
  | (b, k) :: bs, r => collect (↑(s*b) : ℚ) j k (addLinear s j bs r)

private theorem bi_addLinear (u : V) (s : ℤ) (j : Fin 56) (l : LForm) (r : Row 56) :
    (addLinear s j l r).bi u u = (s : ℝ) * u j * val u l + r.bi u u := by
  induction l with
  | nil => simp [addLinear, val]
  | cons p l ih =>
    obtain ⟨b,k⟩ := p
    simp only [addLinear, bi_collect, val, Int.cast_mul, Rat.cast_mul, Rat.cast_intCast, ih]
    ring

/-- Add `w` times the product of two sparse linear forms. -/
private def addProduct (w : ℤ) : LForm → LForm → Row 56 → Row 56
  | [], _, r => r
  | (a, j) :: as, l, r => addLinear (w*a) j l (addProduct w as l r)

private theorem bi_addProduct (u : V) (w : ℤ) (l m : LForm) (r : Row 56) :
    (addProduct w l m r).bi u u = (w : ℝ) * val u l * val u m + r.bi u u := by
  induction l with
  | nil => simp [addProduct, val]
  | cons p l ih =>
    obtain ⟨a,j⟩ := p
    simp only [addProduct, bi_addLinear, val, Int.cast_mul, ih]
    ring

private def addSqDiff (w : ℤ) (l m : LForm) (r : Row 56) : Row 56 :=
  addProduct w l l (addProduct (-2*w) l m (addProduct w m m r))

private theorem bi_addSqDiff (u : V) (w : ℤ) (l m : LForm) (r : Row 56) :
    (addSqDiff w l m r).bi u u = (w : ℝ) * (val u l - val u m)^2 + r.bi u u := by
  simp only [addSqDiff, bi_addProduct, Int.cast_mul, Int.cast_neg, Int.cast_ofNat]
  ring

private def residual (i j : Fin 168) (e : Fin 56) : Row 56 :=
  addSqDiff (-1) (xrow j) (xrow i) (addSqDiff (-3) (yrow j) (yrow i) (qrows e))

/-- The exact coefficient check for the pair `(i,j)` and the proposed base equation `e`. -/
def edgeOK (i j : Fin 168) (e : Fin 56) : Bool :=
  (residual i j e).all fun t => t.coeff == 0

private theorem bi_of_zero (u : V) (r : Row 56) (h : r.all (fun t => t.coeff == 0) = true) :
    r.bi u u = 0 := by
  induction r with
  | nil => rfl
  | cons t ts ih =>
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    simp only [Row.bi, h.1, Rat.cast_zero, zero_mul, zero_add, ih h.2]

private theorem base_eq (u : V) (hF : qsys.eval u = 0) (e : Fin 56) :
    (qrows e).bi u u = 4 := by
  have h := congrFun hF e
  simp [System.eval, qsys, realVec] at h
  linarith only [h]

/-- A successful coefficient check transfers the corresponding base equation. -/
theorem edgeOK_sound (u : V) (hF : qsys.eval u = 0) {i j : Fin 168} {e : Fin 56}
    (h : edgeOK i j e = true) :
    (X u j - X u i)^2 + 3 * (Y u j - Y u i)^2 = 4 := by
  have hz := bi_of_zero u (residual i j e) h
  simp only [residual, bi_addSqDiff, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    base_eq u hF e] at hz
  unfold X Y
  linarith only [hz]

end E97Cert.EdgeCert
