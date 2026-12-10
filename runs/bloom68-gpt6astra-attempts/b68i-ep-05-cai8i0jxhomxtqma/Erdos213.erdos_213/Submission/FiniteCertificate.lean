import FormalConjecturesUtil

/-!
# Finite planar integer-distance certificates

Algebraic certificates for a *fixed* finite planar configuration.  The expanded
polynomials `det3` and `det4` are the coordinate determinants with rows `[1,x,y]`
and `[1,x,y,x^2+y^2]`, respectively.  This file does not assert the existence of
certificates of arbitrary size and does not import `Submission.Spec`.

The main interfaces are `finite_certificate` (real points and integer distances),
`finite_certificate_of_squared_distances` (real points and square equations), and
`integer_certificate` (all input arithmetic over `ℤ`).  For the last interface,
use `p : Fin n → Fin 2 → ℤ`; the certified set is
`Set.range (fun i => intPoint (p i))`.  Its conclusion is exactly the conjunction
inside `Erdos213For`, so it can be used after supplying that set as the witness.
-/

open EuclideanGeometry

namespace Erdos213.FiniteCertificate

/-- The squared norm polynomial, usable over the integers as well as the reals. -/
def squaredNorm {R : Type*} [CommRing R] (a : Fin 2 → R) : R :=
  a 0 ^ 2 + a 1 ^ 2

/-- The squared distance polynomial, not the distance for the function-space metric. -/
def squaredDist {R : Type*} [CommRing R] (a b : Fin 2 → R) : R :=
  (a 0 - b 0) ^ 2 + (a 1 - b 1) ^ 2

/-- The expanded determinant with rows `[1,x,y]`. -/
def det3 {R : Type*} [CommRing R] (a b c : Fin 2 → R) : R :=
  (b 0 - a 0) * (c 1 - a 1) - (c 0 - a 0) * (b 1 - a 1)

/-- The expanded determinant with rows `[1,x,y,x^2+y^2]`. -/
def det4 {R : Type*} [CommRing R] (a b c d : Fin 2 → R) : R :=
  -squaredNorm a * det3 b c d + squaredNorm b * det3 a c d -
    squaredNorm c * det3 a b d + squaredNorm d * det3 a b c

section Algebra

variable {R : Type*} [CommRing R]

/-- Identifies the expanded triple certificate with the usual determinant. -/
theorem det3_eq_matrix_det (a b c : Fin 2 → R) :
    det3 a b c = Matrix.det !![1, a 0, a 1; 1, b 0, b 1; 1, c 0, c 1] := by
  simp [det3, Matrix.det_fin_three]
  ring

/-- Identifies the expanded quadruple certificate with the usual determinant. -/
theorem det4_eq_matrix_det (a b c d : Fin 2 → R) :
    det4 a b c d = Matrix.det
      !![1, a 0, a 1, squaredNorm a;
         1, b 0, b 1, squaredNorm b;
         1, c 0, c 1, squaredNorm c;
         1, d 0, d 1, squaredNorm d] := by
  rw [Matrix.det_succ_column _ 3]
  simp [Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix,
    det4, det3, Fin.succAbove]
  ring

/-- Two scalar multiples of the same direction give a zero triple determinant. -/
theorem det3_eq_zero_of_parametrization (a v : Fin 2 → R) (r s : R) :
    det3 a (fun i => r * v i + a i) (fun i => s * v i + a i) = 0 := by
  simp [det3]
  ring

/-- A common affine-linear formula for `x^2+y^2` makes the quadruple determinant zero. -/
theorem det4_eq_zero_of_lift_relation (a b c d : Fin 2 → R) (u v w : R)
    (ha : squaredNorm a = u * a 0 + v * a 1 + w)
    (hb : squaredNorm b = u * b 0 + v * b 1 + w)
    (hc : squaredNorm c = u * c 0 + v * c 1 + w)
    (hd : squaredNorm d = u * d 0 + v * d 1 + w) :
    det4 a b c d = 0 := by
  rw [det4, ha, hb, hc, hd]
  simp only [det3]
  ring

end Algebra

/-- The Euclidean, rather than supremum-metric, distance in coordinates. -/
theorem dist_coordinates (a b : ℝ²) :
    dist a b = Real.sqrt (squaredDist a b) := by
  simpa only [squaredDist, Fin.sum_univ_two, Real.dist_eq, sq_abs] using
    EuclideanSpace.dist_eq a b

/-- The squared Euclidean distance in coordinates. -/
theorem dist_sq_coordinates (a b : ℝ²) :
    dist a b ^ 2 = squaredDist a b := by
  simpa only [squaredDist, Fin.sum_univ_two, Real.dist_eq, sq_abs] using
    EuclideanSpace.dist_sq_eq a b

/-- Collinearity implies the vanishing of the triple coordinate determinant. -/
theorem det3_eq_zero_of_collinear {a b c : ℝ²} (h : Collinear ℝ {a, b, c}) :
    det3 a b c = 0 := by
  obtain ⟨v, hv⟩ := (collinear_iff_of_mem (by simp : a ∈ ({a, b, c} : Set ℝ²))).mp h
  obtain ⟨r, hr⟩ := hv b (by simp)
  obtain ⟨s, hs⟩ := hv c (by simp)
  rw [hr, hs]
  change det3 (fun i => a i) (fun i => r * v i + a i) (fun i => s * v i + a i) = 0
  exact det3_eq_zero_of_parametrization _ _ _ _

/-- A circle equation gives an affine-linear relation for the squared norm. -/
theorem squaredNorm_eq_of_dist_eq (a center : ℝ²) (radius : ℝ)
    (h : dist a center = radius) :
    squaredNorm a = (2 * center 0) * a 0 + (2 * center 1) * a 1 +
      (radius ^ 2 - squaredNorm center) := by
  have hs := dist_sq_coordinates a center
  rw [h] at hs
  dsimp [squaredDist] at hs
  dsimp [squaredNorm]
  nlinarith only [hs]

/-- Cosphericity implies the vanishing of the quadruple coordinate determinant. -/
theorem det4_eq_zero_of_cospherical {a b c d : ℝ²}
    (h : Cospherical ({a, b, c, d} : Set ℝ²)) : det4 a b c d = 0 := by
  obtain ⟨center, radius, hr⟩ := h
  exact det4_eq_zero_of_lift_relation a b c d (2 * center 0) (2 * center 1)
    (radius ^ 2 - squaredNorm center)
    (squaredNorm_eq_of_dist_eq a center radius (hr a (by simp)))
    (squaredNorm_eq_of_dist_eq b center radius (hr b (by simp)))
    (squaredNorm_eq_of_dist_eq c center radius (hr c (by simp)))
    (squaredNorm_eq_of_dist_eq d center radius (hr d (by simp)))

/-- An integer square root of the coordinate squared distance certifies integer distance.
The root need not be nonnegative: the actual distance is its absolute value. -/
theorem integer_distance_of_squaredDist {a b : ℝ²} {m : ℤ}
    (h : squaredDist a b = (m : ℝ) ^ 2) : dist a b ∈ Set.range Int.cast := by
  refine ⟨|m|, ?_⟩
  rw [dist_coordinates, h, Real.sqrt_sq_eq_abs, Int.cast_abs]

/-- Nonzero triple determinants exclude three collinear points in the range.
No injectivity hypothesis is needed for this part. -/
theorem nonTrilinear_range {n : ℕ} {p : Fin n → ℝ²}
    (h3 : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → det3 (p i) (p j) (p k) ≠ 0) :
    NonTrilinear (Set.range p) := by
  rintro a ⟨i, rfl⟩ b ⟨j, rfl⟩ c ⟨k, rfl⟩ hab hbc hac hcol
  exact h3 i j k (ne_of_apply_ne p hab) (ne_of_apply_ne p hac) (ne_of_apply_ne p hbc)
    (det3_eq_zero_of_collinear hcol)

/-- Nonzero quadruple determinants exclude cospherical four-element subsets of the range.
The `Q.ncard = 4` condition is the one used in `Erdos213For`. -/
theorem noCospherical4subset_range {n : ℕ} {p : Fin n → ℝ²}
    (h4 : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      det4 (p i) (p j) (p k) (p l) ≠ 0) :
    ∀ Q : Set ℝ², Q ⊆ Set.range p ∧ Q.ncard = 4 → ¬ Cospherical Q := by
  rintro Q ⟨hQ, hcard⟩ hcos
  obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, rfl⟩ := Set.ncard_eq_four.mp hcard
  obtain ⟨i, rfl⟩ := hQ (by simp : a ∈ ({a, b, c, d} : Set ℝ²))
  obtain ⟨j, rfl⟩ := hQ (by simp : b ∈ ({p i, b, c, d} : Set ℝ²))
  obtain ⟨k, rfl⟩ := hQ (by simp : c ∈ ({p i, p j, c, d} : Set ℝ²))
  obtain ⟨l, rfl⟩ := hQ (by simp : d ∈ ({p i, p j, p k, d} : Set ℝ²))
  exact h4 i j k l (ne_of_apply_ne p hab) (ne_of_apply_ne p hac)
    (ne_of_apply_ne p had) (ne_of_apply_ne p hbc) (ne_of_apply_ne p hbd)
    (ne_of_apply_ne p hcd) (det4_eq_zero_of_cospherical hcos)

/-- A complete certificate for the range of a finite real-coordinate configuration.
The conclusion is exactly the conjunction required of the witness set in `Erdos213For`. -/
theorem finite_certificate {n : ℕ} (p : Fin n → ℝ²) (hp : Function.Injective p)
    (h3 : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → det3 (p i) (p j) (p k) ≠ 0)
    (h4 : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      det4 (p i) (p j) (p k) (p l) ≠ 0)
    (hdist : ∀ i j, i ≠ j → dist (p i) (p j) ∈ Set.range Int.cast) :
    (Set.range p).Finite ∧ (Set.range p).ncard = n ∧
      NonTrilinear (Set.range p) ∧
      (∀ Q : Set ℝ², Q ⊆ Set.range p ∧ Q.ncard = 4 → ¬ Cospherical Q) ∧
      (Set.range p).Pairwise (fun a b => dist a b ∈ Set.range Int.cast) := by
  refine ⟨Set.finite_range p, ?_, nonTrilinear_range h3, noCospherical4subset_range h4, ?_⟩
  · simpa only [Nat.card_fin] using Set.ncard_range_of_injective hp
  · rintro a ⟨i, rfl⟩ b ⟨j, rfl⟩ hab
    exact hdist i j (ne_of_apply_ne p hab)

/-- The real-coordinate certificate with square-distance equations instead of distances.
Signed integer square roots are allowed. -/
theorem finite_certificate_of_squared_distances {n : ℕ} (p : Fin n → ℝ²)
    (hp : Function.Injective p)
    (h3 : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → det3 (p i) (p j) (p k) ≠ 0)
    (h4 : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      det4 (p i) (p j) (p k) (p l) ≠ 0)
    (hsq : ∀ i j, i ≠ j → ∃ m : ℤ, squaredDist (p i) (p j) = (m : ℝ) ^ 2) :
    (Set.range p).Finite ∧ (Set.range p).ncard = n ∧
      NonTrilinear (Set.range p) ∧
      (∀ Q : Set ℝ², Q ⊆ Set.range p ∧ Q.ncard = 4 → ¬ Cospherical Q) ∧
      (Set.range p).Pairwise (fun a b => dist a b ∈ Set.range Int.cast) := by
  apply finite_certificate p hp h3 h4
  intro i j hij
  obtain ⟨m, hm⟩ := hsq i j hij
  exact integer_distance_of_squaredDist hm

/-- Embed an integer coordinate pair in the Euclidean plane. -/
noncomputable def intPoint (a : Fin 2 → ℤ) : ℝ² :=
  WithLp.toLp 2 (fun i => (a i : ℝ))

@[simp] theorem intPoint_apply (a : Fin 2 → ℤ) (i : Fin 2) :
    intPoint a i = (a i : ℝ) := rfl

/-- Distinct integer pairs represent distinct Euclidean points. -/
theorem intPoint_injective : Function.Injective intPoint := by
  intro a b hab
  funext i
  exact Int.cast_injective (congrArg (fun p : ℝ² => p i) hab)

@[simp] theorem squaredDist_intPoint (a b : Fin 2 → ℤ) :
    squaredDist (intPoint a) (intPoint b) = ((squaredDist a b : ℤ) : ℝ) := by
  simp [squaredDist]

@[simp] theorem det3_intPoint (a b c : Fin 2 → ℤ) :
    det3 (intPoint a) (intPoint b) (intPoint c) = ((det3 a b c : ℤ) : ℝ) := by
  simp [det3]

@[simp] theorem det4_intPoint (a b c d : Fin 2 → ℤ) :
    det4 (intPoint a) (intPoint b) (intPoint c) (intPoint d) = ((det4 a b c d : ℤ) : ℝ) := by
  simp [det4, squaredNorm]

/-- An entirely integer-arithmetic interface: injective integer pairs, nonzero integer
coordinate determinants, and integer-square squared distances certify the embedded range.
For a distance table `d : Fin n → Fin n → ℤ`, supply `⟨d i j, ...⟩` to `hsq`. -/
theorem integer_certificate {n : ℕ} (p : Fin n → Fin 2 → ℤ) (hp : Function.Injective p)
    (h3 : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → det3 (p i) (p j) (p k) ≠ 0)
    (h4 : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      det4 (p i) (p j) (p k) (p l) ≠ 0)
    (hsq : ∀ i j, i ≠ j → ∃ m : ℤ, squaredDist (p i) (p j) = m ^ 2) :
    (Set.range (fun i => intPoint (p i))).Finite ∧
      (Set.range (fun i => intPoint (p i))).ncard = n ∧
      NonTrilinear (Set.range (fun i => intPoint (p i))) ∧
      (∀ Q : Set ℝ², Q ⊆ Set.range (fun i => intPoint (p i)) ∧ Q.ncard = 4 →
        ¬ Cospherical Q) ∧
      (Set.range (fun i => intPoint (p i))).Pairwise
        (fun a b => dist a b ∈ Set.range Int.cast) := by
  apply finite_certificate_of_squared_distances (fun i => intPoint (p i))
    (intPoint_injective.comp hp)
  · intro i j k hij hik hjk
    simpa only [det3_intPoint, ne_eq, Int.cast_eq_zero] using h3 i j k hij hik hjk
  · intro i j k l hij hik hil hjk hjl hkl
    simpa only [det4_intPoint, ne_eq, Int.cast_eq_zero] using h4 i j k l hij hik hil hjk hjl hkl
  · intro i j hij
    obtain ⟨m, hm⟩ := hsq i j hij
    refine ⟨m, ?_⟩
    rw [squaredDist_intPoint]
    exact_mod_cast hm

end Erdos213.FiniteCertificate
