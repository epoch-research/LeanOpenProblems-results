import Submission.Quadratic

/-!
# Algebra for the finite inversive reduction

All coordinates and lengths in this file are rational.  The characteristic is
positive but otherwise unrestricted.  Infinity is only a formal row; it is not
a point equipped with distances.  No arithmetic obstruction is assumed here.
-/

namespace Support.Inversive

/-- The coefficient-coordinate squared norm. -/
def norm (D x y : ℚ) : ℚ := x ^ 2 + D * y ^ 2

/-- Expansion of the four-row determinant `[1,x,y,q]` along its last column. -/
def liftCircle {ι R : Type*} [CommRing R] (q x y : ι → R)
    (i j k l : ι) : R :=
  q l * orient x y i j k - q k * orient x y i j l +
    q j * orient x y i k l - q i * orient x y j k l

theorem weightedCircle_eq_liftCircle {ι R : Type*} [CommRing R]
    (D : R) (x y : ι → R) (i j k l : ι) :
    weightedCircle D x y i j k l =
      liftCircle (fun t => x t ^ 2 + D * y t ^ 2) x y i j k l := by
  simp only [weightedCircle, liftCircle, orient]
  ring

theorem orient_translate {ι R : Type*} [CommRing R]
    (x y : ι → R) (a b : R) (i j k : ι) :
    orient (fun t => x t - a) (fun t => y t - b) i j k = orient x y i j k := by
  simp only [orient]
  ring

theorem weightedCircle_translate {ι R : Type*} [CommRing R]
    (D : R) (x y : ι → R) (a b : R) (i j k l : ι) :
    weightedCircle D (fun t => x t - a) (fun t => y t - b) i j k l =
      weightedCircle D x y i j k l := by
  simp only [weightedCircle]
  ring

theorem orient_reflect {ι R : Type*} [CommRing R] (x y : ι → R) (i j k : ι) :
    orient x (fun t => -y t) i j k = -orient x y i j k := by
  simp only [orient]
  ring

theorem weightedCircle_reflect {ι R : Type*} [CommRing R]
    (D : R) (x y : ι → R) (i j k l : ι) :
    weightedCircle D x (fun t => -y t) i j k l = -weightedCircle D x y i j k l := by
  simp only [weightedCircle]
  ring

theorem orient_reverse {ι R : Type*} [CommRing R] (x y : ι → R) (i j k : ι) :
    orient x y k j i = -orient x y i j k := by
  simp only [orient]
  ring

theorem weightedCircle_reverse {ι R : Type*} [CommRing R]
    (D : R) (x y : ι → R) (i j k l : ι) :
    weightedCircle D x y l k j i = weightedCircle D x y i j k l := by
  simp only [weightedCircle]
  ring

theorem norm_nonneg {D : ℚ} (hD : 0 ≤ D) (x y : ℚ) : 0 ≤ norm D x y :=
  add_nonneg (sq_nonneg _) (mul_nonneg hD (sq_nonneg _))

theorem norm_pos {D x y : ℚ} (hD : 0 < D) (h : (x, y) ≠ (0, 0)) :
    0 < norm D x y := by
  by_cases hx : x = 0
  · have hy : y ≠ 0 := by
      intro hy
      exact h (by simp [hx, hy])
    simpa [norm, hx] using mul_pos hD (sq_pos_of_ne_zero hy)
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hx)
      (mul_nonneg hD.le (sq_nonneg y))

theorem norm_eq_zero_iff {D x y : ℚ} (hD : 0 < D) :
    norm D x y = 0 ↔ x = 0 ∧ y = 0 := by
  constructor
  · intro hz
    by_contra h
    have hp := norm_pos hD (fun he => h (Prod.mk.inj he))
    rw [hz] at hp
    exact lt_irrefl _ hp
  · rintro ⟨rfl, rfl⟩
    simp [norm]

/-- The norm after inversion, with no square-root operation. -/
theorem norm_invert (D x y : ℚ) (hq : norm D x y ≠ 0) :
    norm D (x / norm D x y) (y / norm D x y) = 1 / norm D x y := by
  unfold norm at *
  field_simp

/-- The squared version of the rational distance inversion identity. -/
theorem norm_sub_invert (D x y u v : ℚ)
    (hp : norm D x y ≠ 0) (hq : norm D u v ≠ 0) :
    norm D (x / norm D x y - u / norm D u v)
      (y / norm D x y - v / norm D u v) =
        norm D (x - u) (y - v) / (norm D x y * norm D u v) := by
  unfold norm at *
  field_simp
  ring

/-- Exact rational length certificates after inversion. -/
theorem distance_invert (D x y u v a b r : ℚ)
    (ha : norm D x y = a ^ 2) (hb : norm D u v = b ^ 2)
    (hr : norm D (x - u) (y - v) = r ^ 2)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) :
    norm D (x / norm D x y - u / norm D u v)
      (y / norm D x y - v / norm D u v) = (r / (a * b)) ^ 2 := by
  rw [norm_sub_invert D x y u v (ha ▸ pow_ne_zero 2 ha0) (hb ▸ pow_ne_zero 2 hb0),
    ha, hb, hr]
  simp only [div_pow, mul_pow]

/-- The circle-through-the-center becomes a triangle, with positive denominator. -/
theorem orient_invert {ι : Type*} (D : ℚ) (x y : ι → ℚ) (p i j k : ι)
    (hxp : x p = 0) (hyp : y p = 0)
    (hi : norm D (x i) (y i) ≠ 0) (hj : norm D (x j) (y j) ≠ 0)
    (hk : norm D (x k) (y k) ≠ 0) :
    orient (fun t => x t / norm D (x t) (y t))
      (fun t => y t / norm D (x t) (y t)) i j k =
      weightedCircle D x y p i j k /
        (norm D (x i) (y i) * norm D (x j) (y j) * norm D (x k) (y k)) := by
  simp only [orient, weightedCircle, hxp, hyp, sub_zero]
  unfold norm at *
  field_simp
  ring

/-- Inversion reverses the circle-determinant sign. -/
theorem weightedCircle_invert {ι : Type*} (D : ℚ) (x y : ι → ℚ) (i j k l : ι)
    (hi : norm D (x i) (y i) ≠ 0) (hj : norm D (x j) (y j) ≠ 0)
    (hk : norm D (x k) (y k) ≠ 0) (hl : norm D (x l) (y l) ≠ 0) :
    weightedCircle D (fun t => x t / norm D (x t) (y t))
      (fun t => y t / norm D (x t) (y t)) i j k l =
      -weightedCircle D x y i j k l /
        (norm D (x i) (y i) * norm D (x j) (y j) *
          norm D (x k) (y k) * norm D (x l) (y l)) := by
  rw [weightedCircle_eq_liftCircle, weightedCircle_eq_liftCircle]
  change liftCircle (fun t => norm D (x t / norm D (x t) (y t))
    (y t / norm D (x t) (y t))) _ _ i j k l =
      -liftCircle (fun t => norm D (x t) (y t)) x y i j k l / _
  simp only [liftCircle, norm_invert D (x i) (y i) hi,
    norm_invert D (x j) (y j) hj, norm_invert D (x k) (y k) hk,
    norm_invert D (x l) (y l) hl, orient]
  field_simp
  ring

end Support.Inversive
