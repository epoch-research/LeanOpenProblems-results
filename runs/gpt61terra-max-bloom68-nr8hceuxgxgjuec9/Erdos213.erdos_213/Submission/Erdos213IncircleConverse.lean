import Submission.Erdos213Seven

/-! The coordinate incircle determinant characterizes a circle through a
noncollinear triple.  This is a geometric bridge for the direction-group
argument, independent of integrality or the Erdős conjecture. -/
namespace Erdos213IncircleConverse
open EuclideanGeometry Erdos213Seven
open scoped EuclideanGeometry

lemma point_eq_of_coordinates (a b : ℝ²) (h0 : a 0 = b 0) (h1 : a 1 = b 1) : a = b := by
  apply PiLp.ext
  intro i
  fin_cases i
  · change a 0 = b 0
    exact h0
  · change a 1 = b 1
    exact h1

/-- Vanishing determinant of the difference vectors characterizes
collinearity of a triple. -/
theorem area_zero_collinear (a b c : ℝ²) (harea : realArea2 a b c = 0) :
    Collinear ℝ ({a,b,c} : Set ℝ²) := by
  by_cases hab : a = b
  · subst b
    simpa using collinear_pair ℝ a c
  have hcoord : b 0-a 0 ≠ 0 ∨ b 1-a 1 ≠ 0 := by
    by_contra hn
    push Not at hn
    have he : b = a := point_eq_of_coordinates b a (by linarith [hn.1]) (by linarith [hn.2])
    exact hab he.symm
  apply (collinear_iff_of_mem (show a ∈ ({a,b,c} : Set ℝ²) by simp)).mpr
  refine ⟨b-a, ?_⟩
  intro p hp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with hp | hp | hp
  · subst p
    exact ⟨0, by simp [vadd_eq_add]⟩
  · subst p
    exact ⟨1, by simp [vadd_eq_add]⟩
  · subst p
    rcases hcoord with hx | hy
    · let r : ℝ := (c 0-a 0)/(b 0-a 0)
      refine ⟨r, ?_⟩
      apply point_eq_of_coordinates
      · change c 0 = r*(b 0-a 0)+a 0
        dsimp [r]
        field_simp
        ring
      · change c 1 = r*(b 1-a 1)+a 1
        dsimp [r]
        have hh : (b 0-a 0)*(c 1-a 1) = (b 1-a 1)*(c 0-a 0) := by
          simpa only [realArea2, sub_eq_zero] using harea
        field_simp
        nlinarith
    · let r : ℝ := (c 1-a 1)/(b 1-a 1)
      refine ⟨r, ?_⟩
      apply point_eq_of_coordinates
      · change c 0 = r*(b 0-a 0)+a 0
        dsimp [r]
        have hh : (b 0-a 0)*(c 1-a 1) = (b 1-a 1)*(c 0-a 0) := by
          simpa only [realArea2, sub_eq_zero] using harea
        field_simp
        nlinarith
      · change c 1 = r*(b 1-a 1)+a 1
        dsimp [r]
        field_simp
        ring

lemma noncollinear_area_ne_zero (a b c : ℝ²)
    (h : ¬ Collinear ℝ ({a,b,c} : Set ℝ²)) : realArea2 a b c ≠ 0 :=
  fun hh => h (area_zero_collinear a b c hh)

/-- If the first three points are noncollinear, a zero incircle determinant
constructs the unique common circle explicitly. -/
theorem cospherical_of_incircle_zero (a b c d : ℝ²)
    (harea : realArea2 a b c ≠ 0) (hinc : realIncircle a b c d = 0) :
    Cospherical ({a,b,c,d} : Set ℝ²) := by
  let X : ℝ := b 0-a 0
  let Y : ℝ := b 1-a 1
  let U : ℝ := c 0-a 0
  let V : ℝ := c 1-a 1
  let W : ℝ := d 0-a 0
  let Z : ℝ := d 1-a 1
  let Δ : ℝ := X*V-Y*U
  have hΔ : Δ ≠ 0 := by simpa [Δ,X,Y,U,V,realArea2] using harea
  let B : ℝ := X^2+Y^2
  let C : ℝ := U^2+V^2
  let D : ℝ := W^2+Z^2
  let rx : ℝ := (B*V-C*Y)/(2*Δ)
  let ry : ℝ := (X*C-U*B)/(2*Δ)
  have hB : 2*(rx*X+ry*Y) = B := by
    dsimp only [rx,ry]
    field_simp [hΔ]
    dsimp [Δ]
    ring
  have hC : 2*(rx*U+ry*V) = C := by
    dsimp only [rx,ry]
    field_simp [hΔ]
    dsimp [Δ]
    ring
  have hinc' : Δ*D - (B*V-C*Y)*W - (X*C-U*B)*Z = 0 := by
    have he : Δ*D - (B*V-C*Y)*W - (X*C-U*B)*Z = realIncircle a b c d := by
      dsimp [Δ,B,C,D,X,Y,U,V,W,Z,realIncircle,realD2]
      ring
    rw [he,hinc]
  have hD : 2*(rx*W+ry*Z) = D := by
    dsimp only [rx,ry]
    field_simp [hΔ]
    linear_combination -hinc'
  let o : ℝ² := WithLp.toLp 2 ![a 0+rx,a 1+ry]
  have ho0 : o 0 = a 0+rx := by simp [o]
  have ho1 : o 1 = a 1+ry := by simp [o]
  have hb_sq : dist b o ^ 2 = dist a o ^ 2 := by
    have he : dist b o ^ 2 - dist a o ^ 2 = B - 2*(rx*X+ry*Y) := by
      simp only [dist_sq_coords,realD2,ho0,ho1]
      dsimp [B,X,Y]
      ring
    linarith only [he,hB]
  have hc_sq : dist c o ^ 2 = dist a o ^ 2 := by
    have he : dist c o ^ 2 - dist a o ^ 2 = C - 2*(rx*U+ry*V) := by
      simp only [dist_sq_coords,realD2,ho0,ho1]
      dsimp [C,U,V]
      ring
    linarith only [he,hC]
  have hd_sq : dist d o ^ 2 = dist a o ^ 2 := by
    have he : dist d o ^ 2 - dist a o ^ 2 = D - 2*(rx*W+ry*Z) := by
      simp only [dist_sq_coords,realD2,ho0,ho1]
      dsimp [D,W,Z]
      ring
    linarith only [he,hD]
  have hb : dist b o = dist a o := by nlinarith only [hb_sq, dist_nonneg (x := b) (y := o), dist_nonneg (x := a) (y := o)]
  have hc : dist c o = dist a o := by nlinarith only [hc_sq, dist_nonneg (x := c) (y := o), dist_nonneg (x := a) (y := o)]
  have hd : dist d o = dist a o := by nlinarith only [hd_sq, dist_nonneg (x := d) (y := o), dist_nonneg (x := a) (y := o)]
  refine ⟨o, dist a o, ?_⟩
  intro p hp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> first | rfl | assumption

#print axioms area_zero_collinear
#print axioms cospherical_of_incircle_zero
end Erdos213IncircleConverse
