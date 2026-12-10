import Submission.FivePoints

/-!
# A determinant criterion for four points

The converse to `quad_neg_of_not_convex` is a finite affine-dependence
certificate: the cofactor relation has one coefficient of exceptional sign,
so its point is a convex combination of the other three points.
-/

open EuclideanGeometry

namespace Erdos107.Geometry

private lemma not_convex_of_relation {s : Set ℝ²} {a b c d : ℝ²}
    {w x y z : ℝ} (ha : a ∈ s) (hb : b ∈ s \ {a})
    (hc : c ∈ s \ {a}) (hd : d ∈ s \ {a})
    (hw : w ≠ 0) (hx : 0 ≤ x / (-w)) (hy : 0 ≤ y / (-w))
    (hz : 0 ≤ z / (-w)) (hs : w + x + y + z = 0)
    (hv : ∀ i, w * a i + x * b i + y * c i + z * d i = 0) :
    ¬ ConvexIndep s := by
  intro h
  apply h a ha
  apply mem_convexHull_of_exists_fintype
    (w := ![x / (-w), y / (-w), z / (-w)]) (z := ![b, c, d])
  · intro i
    fin_cases i <;> assumption
  · simp only [Fin.sum_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
      Fin.sum_univ_zero, add_zero]
    field_simp
    linarith
  · intro i
    fin_cases i <;> assumption
  · simp only [Fin.sum_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
      Fin.sum_univ_zero, add_zero]
    ext i
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp
    linear_combination -(hv i)

/-- A negative product of the four triple determinants certifies failure of
convex independence. No separate general-position hypothesis is required. -/
theorem not_convexIndep_of_quad_neg {a b c d : ℝ²} (h : quad a b c d < 0) :
    ¬ ConvexIndep ({a, b, c, d} : Set ℝ²) := by
  have hab : a ≠ b := by rintro rfl; simp [quad, orient] at h
  have hac : a ≠ c := by rintro rfl; simp [quad, orient, mul_comm] at h
  have had : a ≠ d := by rintro rfl; simp [quad, orient, mul_comm] at h
  have hbc : b ≠ c := by rintro rfl; simp [quad, orient, mul_comm] at h
  have hbd : b ≠ d := by rintro rfl; simp [quad, orient, mul_comm] at h
  have hcd : c ≠ d := by rintro rfl; simp [quad, orient, mul_comm] at h
  let w := orient b c d
  let x := -orient a c d
  let y := orient a b d
  let z := -orient a b c
  have hs : w + x + y + z = 0 := by dsimp [w, x, y, z, orient]; ring
  have hv : ∀ i, w * a i + x * b i + y * c i + z * d i = 0 := by
    intro i
    fin_cases i <;> dsimp [w, x, y, z, orient] <;> ring
  have hp : w * x * y * z < 0 := by
    have he : w * x * y * z = quad a b c d := by dsimp [w, x, y, z, quad]; ring
    rwa [he]
  have hn : w ≠ 0 ∧ x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 := by
    simpa only [mul_ne_zero_iff, and_assoc] using ne_of_lt hp
  have ca (h₁ : 0 ≤ x / (-w)) (h₂ : 0 ≤ y / (-w))
      (h₃ : 0 ≤ z / (-w)) : ¬ ConvexIndep ({a, b, c, d} : Set ℝ²) := by
    apply not_convex_of_relation (a := a) (b := b) (c := c) (d := d)
      (w := w) (x := x) (y := y) (z := z)
      (by simp) (by simp_all [eq_comm]) (by simp_all [eq_comm]) (by simp_all [eq_comm]) hn.1 h₁ h₂ h₃
      (by linarith) (by intro i; linear_combination hv i)
  have cb (h₁ : 0 ≤ w / (-x)) (h₂ : 0 ≤ y / (-x))
      (h₃ : 0 ≤ z / (-x)) : ¬ ConvexIndep ({a, b, c, d} : Set ℝ²) := by
    apply not_convex_of_relation (a := b) (b := a) (c := c) (d := d)
      (w := x) (x := w) (y := y) (z := z)
      (by simp) (by simp_all [eq_comm]) (by simp_all [eq_comm]) (by simp_all [eq_comm]) hn.2.1 h₁ h₂ h₃
      (by linarith) (by intro i; linear_combination hv i)
  have cc (h₁ : 0 ≤ w / (-y)) (h₂ : 0 ≤ x / (-y))
      (h₃ : 0 ≤ z / (-y)) : ¬ ConvexIndep ({a, b, c, d} : Set ℝ²) := by
    apply not_convex_of_relation (a := c) (b := a) (c := b) (d := d)
      (w := y) (x := w) (y := x) (z := z)
      (by simp) (by simp_all [eq_comm]) (by simp_all [eq_comm]) (by simp_all [eq_comm]) hn.2.2.1 h₁ h₂ h₃
      (by linarith) (by intro i; linear_combination hv i)
  have cd (h₁ : 0 ≤ w / (-z)) (h₂ : 0 ≤ x / (-z))
      (h₃ : 0 ≤ y / (-z)) : ¬ ConvexIndep ({a, b, c, d} : Set ℝ²) := by
    apply not_convex_of_relation (a := d) (b := a) (c := b) (d := c)
      (w := z) (x := w) (y := x) (z := y)
      (by simp) (by simp_all [eq_comm]) (by simp_all [eq_comm]) (by simp_all [eq_comm]) hn.2.2.2 h₁ h₂ h₃
      (by linarith) (by intro i; linear_combination hv i)
  simp only [mul_neg_iff, mul_pos_iff] at hp
  rcases hp with ⟨hp, hz⟩ | ⟨hp, hz⟩ <;>
    rcases hp with ⟨hp, hy⟩ | ⟨hp, hy⟩ <;>
    rcases hp with ⟨hw, hx⟩ | ⟨hw, hx⟩
  all_goals
    first
    | apply ca <;>
        (rw [div_nonneg_iff]; first
        | left; constructor <;> linarith only [hw, hx, hy, hz]
        | right; constructor <;> linarith only [hw, hx, hy, hz])
    | apply cb <;>
        (rw [div_nonneg_iff]; first
        | left; constructor <;> linarith only [hw, hx, hy, hz]
        | right; constructor <;> linarith only [hw, hx, hy, hz])
    | apply cc <;>
        (rw [div_nonneg_iff]; first
        | left; constructor <;> linarith only [hw, hx, hy, hz]
        | right; constructor <;> linarith only [hw, hx, hy, hz])
    | apply cd <;>
        (rw [div_nonneg_iff]; first
        | left; constructor <;> linarith only [hw, hx, hy, hz]
        | right; constructor <;> linarith only [hw, hx, hy, hz])

/-- For four points with nonzero triple determinants, negativity is exactly
failure of convex independence. -/
theorem quad_neg_iff_not_convexIndep {a b c d : ℝ²}
    (h0 : orient a b c ≠ 0) (h1 : orient a b d ≠ 0)
    (h2 : orient a c d ≠ 0) (h3 : orient b c d ≠ 0) :
    quad a b c d < 0 ↔ ¬ ConvexIndep ({a, b, c, d} : Set ℝ²) :=
  ⟨not_convexIndep_of_quad_neg, quad_neg_of_not_convex h0 h1 h2 h3⟩

/-- For four points with nonzero triple determinants, a positive determinant
product is exactly convex independence. -/
theorem quad_pos_iff_convexIndep {a b c d : ℝ²}
    (h0 : orient a b c ≠ 0) (h1 : orient a b d ≠ 0)
    (h2 : orient a c d ≠ 0) (h3 : orient b c d ≠ 0) :
    0 < quad a b c d ↔ ConvexIndep ({a, b, c, d} : Set ℝ²) := by
  have hn : quad a b c d ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero h0 h1) h2) h3
  constructor
  · intro hp
    by_contra hb
    exact (not_lt_of_ge hp.le) (quad_neg_of_not_convex h0 h1 h2 h3 hb)
  · intro hc
    have hnonneg : 0 ≤ quad a b c d :=
      le_of_not_gt (fun hq ↦ not_convexIndep_of_quad_neg hq hc)
    exact lt_of_le_of_ne hnonneg (Ne.symm hn)

end Erdos107.Geometry
