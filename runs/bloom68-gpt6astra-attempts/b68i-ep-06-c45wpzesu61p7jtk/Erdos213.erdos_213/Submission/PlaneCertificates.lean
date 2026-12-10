import FormalConjecturesUtil

/-!
# Integer-coordinate certificates for planar integral-distance sets

The tests below are polynomial versions of the determinants with rows `(1,x,y)`
and `(1,x,y,x²+y²)`.  Nonzero values rule out collinear triples and cospherical
quadruples, respectively.  All computations can therefore be performed in `ℤ`.
-/

namespace Erdos213Certificates

open EuclideanGeometry

abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The squared length of a coordinate pair. -/
def normSq {R : Type*} [CommRing R] (a : R × R) : R := a.1 ^ 2 + a.2 ^ 2

/-- The determinant of the three rows `(1,x,y)`, after subtracting the first row. -/
def area {R : Type*} [CommRing R] (a b c : R × R) : R :=
  (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

/-- The determinant of the four rows `(1,x,y,x²+y²)`, expanded along the first column
    after subtracting the first row from the other rows. -/
def circle {R : Type*} [CommRing R] (a b c d : R × R) : R :=
  (b.1 - a.1) * ((c.2 - a.2) * (normSq d - normSq a) -
    (normSq c - normSq a) * (d.2 - a.2)) -
  (b.2 - a.2) * ((c.1 - a.1) * (normSq d - normSq a) -
    (normSq c - normSq a) * (d.1 - a.1)) +
  (normSq b - normSq a) * ((c.1 - a.1) * (d.2 - a.2) -
    (c.2 - a.2) * (d.1 - a.1))

/-- Squared distance, as a polynomial in coordinates. -/
def sqDist {R : Type*} [CommRing R] (a b : R × R) : R :=
  (a.1 - b.1) ^ 2 + (a.2 - b.2) ^ 2

/-- Coordinate extraction from the Euclidean plane. -/
def coords (p : Plane) : ℝ × ℝ := (p 0, p 1)

/-- An integer-coordinate point, with the Euclidean rather than the product metric. -/
def point (p : ℤ × ℤ) : Plane := !₂[(p.1 : ℝ), (p.2 : ℝ)]

@[simp] theorem point_zero (p : ℤ × ℤ) : point p 0 = (p.1 : ℝ) := rfl
@[simp] theorem point_one (p : ℤ × ℤ) : point p 1 = (p.2 : ℝ) := rfl

theorem point_injective : Function.Injective point := by
  intro p q h
  have hx := congrArg (fun r : Plane => r 0) h
  have hy := congrArg (fun r : Plane => r 1) h
  apply Prod.ext
  · simpa using hx
  · simpa using hy

theorem dist_sq_coords (a b : Plane) : dist a b ^ 2 = sqDist (coords a) (coords b) := by
  simp [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, sq_abs,
    sqDist, coords]

theorem area_eq_zero_of_collinear {a b c : Plane}
    (h : Collinear ℝ ({a, b, c} : Set Plane)) :
    area (coords a) (coords b) (coords c) = 0 := by
  obtain ⟨v, hv⟩ := (collinear_iff_of_mem (by simp : a ∈ ({a, b, c} : Set Plane))).mp h
  obtain ⟨r, hr⟩ := hv b (by simp)
  obtain ⟨s, hs⟩ := hv c (by simp)
  rw [hr, hs]
  simp [area, coords]
  ring

theorem normSq_sub_of_dist_eq (a b o : Plane) (h : dist b o = dist a o) :
    normSq (coords b) - normSq (coords a) =
      2 * o 0 * (b 0 - a 0) + 2 * o 1 * (b 1 - a 1) := by
  have hh := congrArg (fun t : ℝ => t ^ 2) h
  rw [dist_sq_coords, dist_sq_coords] at hh
  dsimp [normSq, coords, sqDist] at *
  nlinarith [hh]

theorem circle_eq_zero_of_cospherical {a b c d : Plane}
    (h : Cospherical ({a, b, c, d} : Set Plane)) :
    circle (coords a) (coords b) (coords c) (coords d) = 0 := by
  obtain ⟨o, r, hr⟩ := h
  have ha := hr a (by simp)
  have hb := hr b (by simp)
  have hc := hr c (by simp)
  have hd := hr d (by simp)
  have hb' := normSq_sub_of_dist_eq a b o (hb.trans ha.symm)
  have hc' := normSq_sub_of_dist_eq a c o (hc.trans ha.symm)
  have hd' := normSq_sub_of_dist_eq a d o (hd.trans ha.symm)
  unfold circle
  rw [hb', hc', hd']
  dsimp [coords]
  ring

@[simp] theorem area_point (a b c : ℤ × ℤ) :
    area (coords (point a)) (coords (point b)) (coords (point c)) =
      (area a b c : ℤ) := by
  simp [area, coords]

@[simp] theorem circle_point (a b c d : ℤ × ℤ) :
    circle (coords (point a)) (coords (point b)) (coords (point c))
      (coords (point d)) = (circle a b c d : ℤ) := by
  simp [circle, normSq, coords]

@[simp] theorem sqDist_point (a b : ℤ × ℤ) :
    sqDist (coords (point a)) (coords (point b)) = (sqDist a b : ℤ) := by
  simp [sqDist, coords]

theorem not_collinear_of_area_ne_zero {a b c : ℤ × ℤ} (h : area a b c ≠ 0) :
    ¬ Collinear ℝ ({point a, point b, point c} : Set Plane) := by
  intro hc
  have hz := area_eq_zero_of_collinear hc
  rw [area_point] at hz
  exact h (by exact_mod_cast hz)

theorem not_cospherical_of_circle_ne_zero {a b c d : ℤ × ℤ}
    (h : circle a b c d ≠ 0) :
    ¬ Cospherical ({point a, point b, point c, point d} : Set Plane) := by
  intro hc
  have hz := circle_eq_zero_of_cospherical hc
  rw [circle_point] at hz
  exact h (by exact_mod_cast hz)

theorem dist_point_eq {a b : ℤ × ℤ} {d : ℤ}
    (hd : 0 ≤ d) (h : sqDist a b = d ^ 2) : dist (point a) (point b) = (d : ℝ) := by
  apply (sq_eq_sq₀ dist_nonneg (by exact_mod_cast hd)).mp
  rw [dist_sq_coords, sqDist_point, h]
  norm_cast

/-- A triple certificate applies to all distinct points of the coordinate range. -/
theorem nonTrilinear_range {I : Type*} (p : I → ℤ × ℤ)
    (harea : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → area (p i) (p j) (p k) ≠ 0) :
    NonTrilinear (Set.range fun i => point (p i)) := by
  rintro a ⟨i, rfl⟩ b ⟨j, rfl⟩ c ⟨k, rfl⟩ hij hjk hik
  apply not_collinear_of_area_ne_zero
  exact harea i j k (by rintro rfl; exact hij rfl)
    (by rintro rfl; exact hjk rfl) (by rintro rfl; exact hik rfl)

/-- A quadruple certificate rules out every four-point cospherical subset. -/
theorem not_cospherical_four_subsets {I : Type*} (p : I → ℤ × ℤ)
    (hcircle : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      circle (p i) (p j) (p k) (p l) ≠ 0) :
    ∀ Q : Set Plane, Q ⊆ Set.range (fun i => point (p i)) ∧ Q.ncard = 4 →
      ¬ Cospherical Q := by
  rintro Q ⟨hQ, hcard⟩
  obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, rfl⟩ := Set.ncard_eq_four.mp hcard
  have ha := hQ (by simp : a ∈ ({a, b, c, d} : Set Plane))
  have hb := hQ (by simp : b ∈ ({a, b, c, d} : Set Plane))
  have hc := hQ (by simp : c ∈ ({a, b, c, d} : Set Plane))
  have hd := hQ (by simp : d ∈ ({a, b, c, d} : Set Plane))
  rcases ha with ⟨i, rfl⟩
  rcases hb with ⟨j, rfl⟩
  rcases hc with ⟨k, rfl⟩
  rcases hd with ⟨l, rfl⟩
  apply not_cospherical_of_circle_ne_zero
  exact hcircle i j k l (by rintro rfl; exact hab rfl)
    (by rintro rfl; exact hac rfl) (by rintro rfl; exact had rfl)
    (by rintro rfl; exact hbc rfl) (by rintro rfl; exact hbd rfl)
    (by rintro rfl; exact hcd rfl)

/-- A nonnegative integral square-root certificate for each squared distance. -/
theorem pairwise_dist_range {I : Type*} (p : I → ℤ × ℤ) (d : I → I → ℤ)
    (hd : ∀ i j, 0 ≤ d i j ∧ sqDist (p i) (p j) = d i j ^ 2) :
    (Set.range fun i => point (p i)).Pairwise
      (fun a b => dist a b ∈ Set.range Int.cast) := by
  rintro a ⟨i, rfl⟩ b ⟨j, rfl⟩ _
  exact ⟨d i j, (dist_point_eq (hd i j).1 (hd i j).2).symm⟩

/-- A reusable finite-coordinate certificate for the exact geometric conditions at a
    fixed cardinality.  The hypotheses only concern finite data and integer arithmetic. -/
theorem finite_coordinate_certificate {n : ℕ} (p : Fin n → ℤ × ℤ)
    (d : Fin n → Fin n → ℤ) (hp : Function.Injective p)
    (harea : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → area (p i) (p j) (p k) ≠ 0)
    (hcircle : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      circle (p i) (p j) (p k) (p l) ≠ 0)
    (hd : ∀ i j, 0 ≤ d i j ∧ sqDist (p i) (p j) = d i j ^ 2) :
    ∃ S : Set Plane, S.Finite ∧ S.ncard = n ∧ NonTrilinear S ∧
      (∀ Q : Set Plane, Q ⊆ S ∧ Q.ncard = 4 → ¬ Cospherical Q) ∧
      S.Pairwise (fun a b => dist a b ∈ Set.range Int.cast) := by
  refine ⟨Set.range (fun i => point (p i)), Set.finite_range _, ?_,
    nonTrilinear_range p harea, not_cospherical_four_subsets p hcircle,
    pairwise_dist_range p d hd⟩
  simpa only [Function.comp_def, Nat.card_fin] using
    Set.ncard_range_of_injective (point_injective.comp hp)

end Erdos213Certificates
