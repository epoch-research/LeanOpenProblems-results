import Submission.RationalReduction

/-!
# Exact certificates with a common quadratic characteristic

The Euclidean points certified here have coordinates `(x i, sqrt D * y i)`,
where `D > 0`, `x i`, and `y i` are rational.  Only the distances, not the
Cartesian coordinates, are required to be rational.  All certificate fields
are finite rational arithmetic tests.  Their geometric soundness is proved
using the determinant lemmas in `Submission.Certificates`; integral-distance
existence then follows from `Submission.RationalReduction`.

The final example is the characteristic-2002, diameter-22270 heptagon of
Kreisel and Kurz, arXiv:0804.1303, equation (1) and Figure 1.  We certify the
example and its diameter, not the paper's exhaustive-search minimality claim,
and make no assertion about configurations of arbitrary cardinality.
-/

namespace Erdos213Certificates

open EuclideanGeometry

/-- The circle determinant for coordinates `(x, sqrt D * y)`, with the common
factor `sqrt D` removed.  The last column is `q = x² + D*y²`. -/
def weightedCircleDet {ι R : Type*} [CommRing R] (D : R) (x y : ι → R)
    (i j k l : ι) : R :=
  let q := fun a => x a ^ 2 + D * y a ^ 2
  (x j - x i) * ((y k - y i) * (q l - q i) - (q k - q i) * (y l - y i)) -
  (y j - y i) * ((x k - x i) * (q l - q i) - (q k - q i) * (x l - x i)) +
  (q j - q i) * ((x k - x i) * (y l - y i) - (y k - y i) * (x l - x i))

@[simp]
theorem tripleDet_ratCast {ι : Type*} (x y : ι → ℚ) (i j k : ι) :
    tripleDet (fun a => (x a : ℝ)) (fun a => (y a : ℝ)) i j k =
      (tripleDet x y i j k : ℚ) := by
  simp [tripleDet]

@[simp]
theorem weightedCircleDet_ratCast {ι : Type*} (D : ℚ) (x y : ι → ℚ)
    (i j k l : ι) :
    weightedCircleDet (D : ℝ) (fun a => (x a : ℝ)) (fun a => (y a : ℝ)) i j k l =
      (weightedCircleDet D x y i j k l : ℚ) := by
  simp [weightedCircleDet]

/-- Scaling the vertical coordinate scales the triangle determinant. -/
theorem tripleDet_mul_y {ι R : Type*} [CommRing R] (s : R) (x y : ι → R)
    (i j k : ι) :
    tripleDet x (fun a => s * y a) i j k = s * tripleDet x y i j k := by
  dsimp [tripleDet]
  ring

/-- The weighted circle test is the actual Euclidean circle test divided by
its common vertical scale.  This identity is purely polynomial. -/
theorem circleDet_mul_y {ι R : Type*} [CommRing R] (s : R) (x y : ι → R)
    (i j k l : ι) :
    circleDet x (fun a => s * y a) i j k l =
      s * weightedCircleDet (s ^ 2) x y i j k l := by
  dsimp [circleDet, weightedCircleDet]
  ring

/-- A finite rational-arithmetic certificate, allowing a common positive
rational characteristic.  Injectivity is required of coordinate *pairs*;
neither coordinate separately need be injective. -/
structure QuadraticCertificate (n : ℕ) where
  D : ℚ
  D_pos : 0 < D
  x : Fin n → ℚ
  y : Fin n → ℚ
  d : Fin n → Fin n → ℚ
  coordinates_injective : Function.Injective (fun i => (x i, y i))
  triple_nonzero : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → tripleDet x y i j k ≠ 0
  circle_nonzero : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
    weightedCircleDet D x y i j k l ≠ 0
  distance_nonneg : ∀ i j, 0 ≤ d i j
  distance_sq : ∀ i j, d i j ^ 2 = (x i - x j) ^ 2 + D * (y i - y j) ^ 2

namespace QuadraticCertificate

variable {n : ℕ} (C : QuadraticCertificate n)

/-- The actual realization uses the Euclidean norm, not the product sup norm. -/
noncomputable def point (i : Fin n) : Plane :=
  WithLp.toLp 2 ![(C.x i : ℝ), Real.sqrt (C.D : ℝ) * (C.y i : ℝ)]

@[simp] theorem point_zero (i : Fin n) : C.point i 0 = (C.x i : ℝ) := rfl
@[simp] theorem point_one (i : Fin n) :
    C.point i 1 = Real.sqrt (C.D : ℝ) * (C.y i : ℝ) := rfl

theorem sqrt_pos : 0 < Real.sqrt (C.D : ℝ) :=
  Real.sqrt_pos.mpr (by exact_mod_cast C.D_pos)

theorem sqrt_ne_zero : Real.sqrt (C.D : ℝ) ≠ 0 := C.sqrt_pos.ne'

theorem sqrt_sq : Real.sqrt (C.D : ℝ) ^ 2 = (C.D : ℝ) :=
  Real.sq_sqrt (by exact_mod_cast C.D_pos.le)

theorem point_injective : Function.Injective C.point := by
  intro i j h
  apply C.coordinates_injective
  have hx := congrArg (fun p : Plane => p 0) h
  have hy := congrArg (fun p : Plane => p 1) h
  simp only [point_zero, Rat.cast_inj] at hx
  simp only [point_one] at hy
  have hy' : C.y i = C.y j := by
    exact_mod_cast (mul_left_cancel₀ C.sqrt_ne_zero hy)
  exact Prod.ext hx hy'

/-- The nonnegative rational matrix is the unsquared Euclidean distance matrix. -/
theorem dist_eq (i j : Fin n) : dist (C.point i) (C.point j) = (C.d i j : ℝ) := by
  have hs : (C.d i j : ℝ) ^ 2 =
      ((C.x i : ℝ) - (C.x j : ℝ)) ^ 2 +
        (C.D : ℝ) * ((C.y i : ℝ) - (C.y j : ℝ)) ^ 2 := by
    exact_mod_cast C.distance_sq i j
  have hn : (0 : ℝ) ≤ (C.d i j : ℝ) := by exact_mod_cast C.distance_nonneg i j
  have hd := dist_sq_coordinates (C.point i) (C.point j)
  rw [point_zero, point_zero, point_one, point_one, ← mul_sub, mul_pow, C.sqrt_sq] at hd
  nlinarith [dist_nonneg (x := C.point i) (y := C.point j)]

theorem not_collinear (i j k : Fin n) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    ¬ Collinear ℝ {C.point i, C.point j, C.point k} := by
  intro h
  have hz := tripleDet_eq_zero_of_collinear C.point i j k h
  simp only [point_zero, point_one, tripleDet_mul_y, tripleDet_ratCast] at hz
  have hz' := (mul_eq_zero.mp hz).resolve_left C.sqrt_ne_zero
  exact C.triple_nonzero i j k hij hjk hik (by exact_mod_cast hz')

theorem not_cospherical (i j k l : Fin n)
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    ¬ Cospherical {C.point i, C.point j, C.point k, C.point l} := by
  intro h
  have hz := circleDet_eq_zero_of_cospherical C.point i j k l h
  simp only [point_zero, point_one, circleDet_mul_y, C.sqrt_sq,
    weightedCircleDet_ratCast] at hz
  have hz' := (mul_eq_zero.mp hz).resolve_left C.sqrt_ne_zero
  exact C.circle_nonzero i j k l hij hik hil hjk hjl hkl (by exact_mod_cast hz')

/-- The explicit finite witness set. -/
def points : Set Plane := Set.range C.point

theorem points_finite : C.points.Finite := Set.finite_range _

theorem points_ncard : C.points.ncard = n := by
  simpa [points] using Set.ncard_range_of_injective C.point_injective

theorem points_nonTrilinear : NonTrilinear C.points := by
  intro a ha b hb c hc hab hbc hac
  obtain ⟨i, rfl⟩ := ha
  obtain ⟨j, rfl⟩ := hb
  obtain ⟨k, rfl⟩ := hc
  exact C.not_collinear i j k (fun h => hab (congrArg C.point h))
    (fun h => hbc (congrArg C.point h)) (fun h => hac (congrArg C.point h))

theorem points_no_four_cospherical (T : Set Plane) (hT : T ⊆ C.points)
    (hcard : T.ncard = 4) : ¬ Cospherical T := by
  obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, rfl⟩ := Set.ncard_eq_four.mp hcard
  obtain ⟨i, rfl⟩ := hT (show a ∈ ({a, b, c, d} : Set Plane) by simp)
  obtain ⟨j, rfl⟩ := hT (show b ∈ ({C.point i, b, c, d} : Set Plane) by simp)
  obtain ⟨k, rfl⟩ := hT (show c ∈ ({C.point i, C.point j, c, d} : Set Plane) by simp)
  obtain ⟨l, rfl⟩ := hT (show d ∈ ({C.point i, C.point j, C.point k, d} : Set Plane) by simp)
  exact C.not_cospherical i j k l
    (fun h => hab (congrArg C.point h)) (fun h => hac (congrArg C.point h))
    (fun h => had (congrArg C.point h)) (fun h => hbc (congrArg C.point h))
    (fun h => hbd (congrArg C.point h)) (fun h => hcd (congrArg C.point h))

theorem points_dist_rational {a b : Plane} (ha : a ∈ C.points) (hb : b ∈ C.points) :
    dist a b ∈ Set.range (Rat.cast : ℚ → ℝ) := by
  obtain ⟨i, rfl⟩ := ha
  obtain ⟨j, rfl⟩ := hb
  exact ⟨C.d i j, (C.dist_eq i j).symm⟩

/-- Geometric soundness of the finite rational arithmetic tests. -/
theorem rationalConfiguration (C : QuadraticCertificate n) : RationalConfiguration n := by
  refine ⟨C.points, C.points_finite, C.points_ncard, C.points_nonTrilinear,
    C.points_no_four_cospherical, ?_⟩
  intro a ha b hb _
  exact C.points_dist_rational ha hb

/-- Integral-distance existence via the existing denominator-clearing reduction.
This does not assert that the original coordinates or distances are integral. -/
theorem configuration (C : QuadraticCertificate n) : Configuration n :=
  C.rationalConfiguration.integral

end QuadraticCertificate

/-- Horizontal coordinates of the Kreisel--Kurz heptagon, with the diameter
placed from `(0, 0)` to `(22270, 0)`. -/
def heptagon2002X : Fin 7 → ℚ :=
  ![0, 22270, 26127018 / 2227, 245363 / 17, 17615968 / 2227,
    56068 / 17, 19079044 / 2227]

/-- Coefficients of `sqrt 2002` in the vertical coordinates.  Taking the third
point above the baseline, distances to it determine the remaining signs. -/
def heptagon2002Y : Fin 7 → ℚ :=
  ![0, 0, 932064 / 2227, 3144 / 17, 238464 / 2227, 3144 / 17, -54168 / 2227]

/-- The exact distance matrix in equation (1) of arXiv:0804.1303 (`rare.tex`). -/
def heptagon2002Distances : Fin 7 → Fin 7 → ℤ :=
  ![![0, 22270, 22098, 16637, 9248, 8908, 8636],
    ![22270, 0, 21488, 11397, 15138, 20698, 13746],
    ![22098, 21488, 0, 10795, 14450, 13430, 20066],
    ![16637, 11397, 10795, 0, 7395, 11135, 11049],
    ![9248, 15138, 14450, 7395, 0, 5780, 5916],
    ![8908, 20698, 13430, 11135, 5780, 0, 10744],
    ![8636, 13746, 20066, 11049, 5916, 10744, 0]]

/-- Exact reconstruction of each x-coordinate from its distances to the two
ends of the diameter: `xᵢ = (d₀ᵢ² + d₀₁² - d₁ᵢ²) / (2*d₀₁)`. -/
theorem heptagon2002X_from_distances (i : Fin 7) :
    heptagon2002X i =
      ((heptagon2002Distances 0 i : ℚ) ^ 2 + (heptagon2002Distances 0 1 : ℚ) ^ 2 -
        (heptagon2002Distances 1 i : ℚ) ^ 2) /
          (2 * (heptagon2002Distances 0 1 : ℚ)) := by
  fin_cases i <;> norm_num [heptagon2002X, heptagon2002Distances]

/-- The remaining squared height has exactly the common factor `2002`. -/
theorem heptagon2002Y_sq_from_distances (i : Fin 7) :
    (2002 : ℚ) * heptagon2002Y i ^ 2 =
      (heptagon2002Distances 0 i : ℚ) ^ 2 - heptagon2002X i ^ 2 := by
  fin_cases i <;> norm_num [heptagon2002X, heptagon2002Y, heptagon2002Distances]

/-- The distances to point 2 reconstruct the signed heights once its positive
height is chosen.  Thus the final negative sign is fixed by the matrix, rather
than guessed from a drawing. -/
theorem heptagon2002Y_from_distances (i : Fin 7) :
    heptagon2002Y i =
      ((heptagon2002Distances 0 i : ℚ) ^ 2 + (heptagon2002Distances 0 2 : ℚ) ^ 2 -
        (heptagon2002Distances 2 i : ℚ) ^ 2 -
        2 * heptagon2002X 2 * heptagon2002X i) /
          (2 * 2002 * heptagon2002Y 2) := by
  revert i
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- Kernel-checked rational arithmetic for the characteristic-2002 example.
Every ordered pair and every distinct ordered triple and quadruple is checked.
In particular, the signs of the heights are checked against the entire matrix. -/
def heptagon2002Certificate : QuadraticCertificate 7 where
  D := 2002
  D_pos := by norm_num
  x := heptagon2002X
  y := heptagon2002Y
  d := fun i j => (heptagon2002Distances i j : ℚ)
  coordinates_injective := by decide +kernel
  triple_nonzero := by decide +kernel
  circle_nonzero := by decide +kernel
  distance_nonneg := by decide +kernel
  distance_sq := by decide +kernel

/-- The matrix from the paper is the actual Euclidean distance matrix, without
any dilation or change of normalization. -/
theorem heptagon2002_dist_eq (i j : Fin 7) :
    dist (heptagon2002Certificate.point i) (heptagon2002Certificate.point j) =
      (heptagon2002Distances i j : ℝ) := by
  rw [heptagon2002Certificate.dist_eq]
  exact Rat.cast_intCast (heptagon2002Distances i j)

/-- The original, unscaled heptagon in the Euclidean plane. -/
def heptagon2002Points : Set Plane := heptagon2002Certificate.points

/-- All geometric conditions hold for the original witness, whose distances
are already integral despite its nonrational Cartesian y-coordinates. -/
theorem heptagon2002Points_spec :
    heptagon2002Points.Finite ∧ heptagon2002Points.ncard = 7 ∧
    NonTrilinear heptagon2002Points ∧
    (∀ T ⊆ heptagon2002Points, T.ncard = 4 → ¬ Cospherical T) ∧
    heptagon2002Points.Pairwise (fun a b => dist a b ∈ Set.range (Int.cast : ℤ → ℝ)) := by
  refine ⟨heptagon2002Certificate.points_finite, heptagon2002Certificate.points_ncard,
    heptagon2002Certificate.points_nonTrilinear,
    heptagon2002Certificate.points_no_four_cospherical, ?_⟩
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _
  exact ⟨heptagon2002Distances i j, (heptagon2002_dist_eq i j).symm⟩

/-- Every entry of the exact distance matrix is at most the baseline length. -/
theorem heptagon2002Distances_le : ∀ i j, heptagon2002Distances i j ≤ 22270 := by
  decide

/-- The Euclidean diameter is exactly 22270, attained by points 0 and 1.
This is not a claim of minimality among all seven-point configurations. -/
theorem heptagon2002Points_diameter : Metric.diam heptagon2002Points = 22270 := by
  apply le_antisymm
  · apply Metric.diam_le_of_forall_dist_le (by norm_num)
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    rw [heptagon2002_dist_eq]
    exact_mod_cast heptagon2002Distances_le i j
  · have h := Metric.dist_le_diam_of_mem heptagon2002Certificate.points_finite.isBounded
      (show heptagon2002Certificate.point 0 ∈ heptagon2002Points from ⟨0, rfl⟩)
      (show heptagon2002Certificate.point 1 ∈ heptagon2002Points from ⟨1, rfl⟩)
    rw [heptagon2002_dist_eq] at h
    simpa [heptagon2002Distances, heptagon2002Points] using h

/-- The rational-distance existence theorem furnished by the quadratic certificate. -/
theorem rationalConfiguration_heptagon2002 : RationalConfiguration 7 :=
  heptagon2002Certificate.rationalConfiguration

/-- Integral-distance existence, explicitly through the existing rational reduction. -/
theorem configuration_heptagon2002 : Configuration 7 :=
  heptagon2002Certificate.configuration

end Erdos213Certificates

-- Trust audit: only propext, Classical.choice, and Quot.sound are allowed.
#print axioms Erdos213Certificates.tripleDet_mul_y
#print axioms Erdos213Certificates.circleDet_mul_y
#print axioms Erdos213Certificates.QuadraticCertificate.point_injective
#print axioms Erdos213Certificates.QuadraticCertificate.dist_eq
#print axioms Erdos213Certificates.QuadraticCertificate.not_collinear
#print axioms Erdos213Certificates.QuadraticCertificate.not_cospherical
#print axioms Erdos213Certificates.QuadraticCertificate.rationalConfiguration
#print axioms Erdos213Certificates.QuadraticCertificate.configuration
#print axioms Erdos213Certificates.heptagon2002X_from_distances
#print axioms Erdos213Certificates.heptagon2002Y_sq_from_distances
#print axioms Erdos213Certificates.heptagon2002Y_from_distances
#print axioms Erdos213Certificates.heptagon2002Certificate
#print axioms Erdos213Certificates.heptagon2002_dist_eq
#print axioms Erdos213Certificates.heptagon2002Points_spec
#print axioms Erdos213Certificates.heptagon2002Points_diameter
#print axioms Erdos213Certificates.rationalConfiguration_heptagon2002
#print axioms Erdos213Certificates.configuration_heptagon2002

