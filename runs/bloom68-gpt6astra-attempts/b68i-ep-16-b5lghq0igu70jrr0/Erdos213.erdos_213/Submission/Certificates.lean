import FormalConjecturesUtil

/-!
# Exact planar integral-distance certificates

These helpers are independent of `Submission.Spec`.  They certify finite examples,
not the existence of configurations of every cardinality.

The circle test is the explicit three-by-three determinant of the differences of
rows `(x, y, x² + y²)`.  Equivalently, up to sign it is the usual four-by-four
circle determinant with rows `(x, y, x² + y², 1)`.
-/

namespace Erdos213Certificates

open EuclideanGeometry

abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The oriented double area of a triangle, written as an exact polynomial. -/
def tripleDet {ι R : Type*} [CommRing R] (x y : ι → R) (i j k : ι) : R :=
  (x j - x i) * (y k - y i) - (y j - y i) * (x k - x i)

/-- The circle determinant after subtracting the first row from the other rows. -/
def circleDet {ι R : Type*} [CommRing R] (x y : ι → R) (i j k l : ι) : R :=
  let q := fun a => x a ^ 2 + y a ^ 2
  (x j - x i) * ((y k - y i) * (q l - q i) - (q k - q i) * (y l - y i)) -
  (y j - y i) * ((x k - x i) * (q l - q i) - (q k - q i) * (x l - x i)) +
  (q j - q i) * ((x k - x i) * (y l - y i) - (y k - y i) * (x l - x i))

@[simp]
theorem tripleDet_intCast {ι : Type*} (x y : ι → ℤ) (i j k : ι) :
    tripleDet (fun a => (x a : ℝ)) (fun a => (y a : ℝ)) i j k =
      (tripleDet x y i j k : ℤ) := by
  simp [tripleDet]

@[simp]
theorem circleDet_intCast {ι : Type*} (x y : ι → ℤ) (i j k l : ι) :
    circleDet (fun a => (x a : ℝ)) (fun a => (y a : ℝ)) i j k l =
      (circleDet x y i j k l : ℤ) := by
  simp [circleDet]

/-- Integer coordinates, interpreted in the Euclidean (not sup-norm) plane. -/
noncomputable def intPoint (x y : ℤ) : Plane :=
  WithLp.toLp 2 ![(x : ℝ), (y : ℝ)]

@[simp] theorem intPoint_zero (x y : ℤ) : intPoint x y 0 = (x : ℝ) := rfl
@[simp] theorem intPoint_one (x y : ℤ) : intPoint x y 1 = (y : ℝ) := rfl

/-- Squared distance in the Euclidean plane in terms of coordinates. -/
theorem dist_sq_coordinates (a b : Plane) :
    dist a b ^ 2 = (a 0 - b 0) ^ 2 + (a 1 - b 1) ^ 2 := by
  simp [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq]

/-- Collinearity forces the triangle polynomial to vanish. -/
theorem tripleDet_eq_zero_of_collinear {ι : Type*} (p : ι → Plane) (i j k : ι)
    (h : Collinear ℝ {p i, p j, p k}) :
    tripleDet (fun a => p a 0) (fun a => p a 1) i j k = 0 := by
  obtain ⟨v, hv⟩ := (collinear_iff_of_mem (show p i ∈ ({p i, p j, p k} : Set Plane)
    by simp)).mp h
  obtain ⟨s, hs⟩ := hv (p j) (by simp)
  obtain ⟨t, ht⟩ := hv (p k) (by simp)
  have hs0 := congrArg (fun a : Plane => a 0) hs
  have hs1 := congrArg (fun a : Plane => a 1) hs
  have ht0 := congrArg (fun a : Plane => a 0) ht
  have ht1 := congrArg (fun a : Plane => a 1) ht
  simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hs0 hs1 ht0 ht1
  simp only [tripleDet, hs0, hs1, ht0, ht1]
  ring

/-- Four points on a sphere have zero circle polynomial. -/
theorem circleDet_eq_zero_of_cospherical {ι : Type*} (p : ι → Plane) (i j k l : ι)
    (h : Cospherical {p i, p j, p k, p l}) :
    circleDet (fun a => p a 0) (fun a => p a 1) i j k l = 0 := by
  obtain ⟨c, r, hr⟩ := h
  have hsq (a : Plane) (ha : a ∈ ({p i, p j, p k, p l} : Set Plane)) :
      (a 0 - c 0) ^ 2 + (a 1 - c 1) ^ 2 = r ^ 2 := by
    rw [← dist_sq_coordinates, hr a ha]
  have hdiff (a : Plane) (ha : a ∈ ({p i, p j, p k, p l} : Set Plane)) :
      (a 0 ^ 2 + a 1 ^ 2) - (p i 0 ^ 2 + p i 1 ^ 2) =
        2 * c 0 * (a 0 - p i 0) + 2 * c 1 * (a 1 - p i 1) := by
    nlinarith [hsq a ha, hsq (p i) (by simp)]
  simp only [circleDet]
  rw [hdiff (p j) (by simp), hdiff (p k) (by simp), hdiff (p l) (by simp)]
  ring

/-- A finite integral-distance configuration in the plane in general position.
This is an abstract helper property, with no reference to a problem statement. -/
def Configuration (n : ℕ) : Prop :=
  ∃ S : Set Plane, S.Finite ∧ S.ncard = n ∧ NonTrilinear S ∧
    (∀ T ⊆ S, T.ncard = 4 → ¬ Cospherical T) ∧
    S.Pairwise (fun a b => dist a b ∈ Set.range (Int.cast : ℤ → ℝ))

/-- Entirely integral, finite data sufficient for a `Configuration n`.
The tests apply to all distinct indices; there are no floating-point assumptions. -/
structure ExactCertificate (n : ℕ) where
  x : Fin n → ℤ
  y : Fin n → ℤ
  d : Fin n → Fin n → ℤ
  coordinates_injective : Function.Injective (fun i => (x i, y i))
  triple_nonzero : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → tripleDet x y i j k ≠ 0
  circle_nonzero : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
    circleDet x y i j k l ≠ 0
  distance_nonneg : ∀ i j, 0 ≤ d i j
  distance_sq : ∀ i j, d i j ^ 2 = (x i - x j) ^ 2 + (y i - y j) ^ 2

namespace ExactCertificate

variable {n : ℕ} (C : ExactCertificate n)

/-- The actual Euclidean realization of the integral coordinates. -/
noncomputable def point (i : Fin n) : Plane := intPoint (C.x i) (C.y i)

@[simp] theorem point_zero (i : Fin n) : C.point i 0 = (C.x i : ℝ) := rfl
@[simp] theorem point_one (i : Fin n) : C.point i 1 = (C.y i : ℝ) := rfl

theorem point_injective : Function.Injective C.point := by
  intro i j h
  apply C.coordinates_injective
  have hx := congrArg (fun p : Plane => p 0) h
  have hy := congrArg (fun p : Plane => p 1) h
  simp only [point_zero, point_one, Int.cast_inj] at hx hy
  exact Prod.ext hx hy

/-- The certified matrix gives the actual (unsquared) Euclidean distances. -/
theorem dist_eq (i j : Fin n) : dist (C.point i) (C.point j) = (C.d i j : ℝ) := by
  have hs : (C.d i j : ℝ) ^ 2 =
      ((C.x i : ℝ) - (C.x j : ℝ)) ^ 2 + ((C.y i : ℝ) - (C.y j : ℝ)) ^ 2 := by
    exact_mod_cast C.distance_sq i j
  have hn : (0 : ℝ) ≤ (C.d i j : ℝ) := by exact_mod_cast C.distance_nonneg i j
  have hd := dist_sq_coordinates (C.point i) (C.point j)
  simp only [point_zero, point_one] at hd
  nlinarith [dist_nonneg (x := C.point i) (y := C.point j)]

theorem not_collinear (i j k : Fin n) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    ¬ Collinear ℝ {C.point i, C.point j, C.point k} := by
  intro h
  have hz := tripleDet_eq_zero_of_collinear C.point i j k h
  simp only [point_zero, point_one, tripleDet_intCast, Int.cast_eq_zero] at hz
  exact C.triple_nonzero i j k hij hjk hik hz

theorem not_cospherical (i j k l : Fin n)
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    ¬ Cospherical {C.point i, C.point j, C.point k, C.point l} := by
  intro h
  have hz := circleDet_eq_zero_of_cospherical C.point i j k l h
  simp only [point_zero, point_one, circleDet_intCast, Int.cast_eq_zero] at hz
  exact C.circle_nonzero i j k l hij hik hil hjk hjl hkl hz

/-- A convenient explicitly named witness set. -/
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

theorem points_no_four_cospherical (T : Set Plane) (hT : T ⊆ C.points) (hcard : T.ncard = 4) :
    ¬ Cospherical T := by
  obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, rfl⟩ := Set.ncard_eq_four.mp hcard
  obtain ⟨i, rfl⟩ := hT (show a ∈ ({a, b, c, d} : Set Plane) by simp)
  obtain ⟨j, rfl⟩ := hT (show b ∈ ({C.point i, b, c, d} : Set Plane) by simp)
  obtain ⟨k, rfl⟩ := hT (show c ∈ ({C.point i, C.point j, c, d} : Set Plane) by simp)
  obtain ⟨l, rfl⟩ := hT (show d ∈ ({C.point i, C.point j, C.point k, d} : Set Plane) by simp)
  exact C.not_cospherical i j k l
    (fun h => hab (congrArg C.point h)) (fun h => hac (congrArg C.point h))
    (fun h => had (congrArg C.point h)) (fun h => hbc (congrArg C.point h))
    (fun h => hbd (congrArg C.point h)) (fun h => hcd (congrArg C.point h))

/-- In fact the distance is integral even when the two points coincide. -/
theorem points_dist_integral {a b : Plane} (ha : a ∈ C.points) (hb : b ∈ C.points) :
    dist a b ∈ Set.range (Int.cast : ℤ → ℝ) := by
  obtain ⟨i, rfl⟩ := ha
  obtain ⟨j, rfl⟩ := hb
  exact ⟨C.d i j, (C.dist_eq i j).symm⟩

/-- Soundness of the exact integer certificate. -/
theorem configuration (C : ExactCertificate n) : Configuration n := by
  refine ⟨C.points, C.points_finite, C.points_ncard, C.points_nonTrilinear,
    C.points_no_four_cospherical, ?_⟩
  intro a ha b hb _
  exact C.points_dist_integral ha hb

end ExactCertificate

/-- The abstract configuration property is downward closed, including cardinality zero. -/
theorem Configuration.mono {m n : ℕ} (hn : Configuration n) (hmn : m ≤ n) :
    Configuration m := by
  obtain ⟨S, hfin, hcard, htri, hcircle, hdist⟩ := hn
  obtain ⟨T, hTS, hTcard⟩ := Set.exists_subset_card_eq (show m ≤ S.ncard by omega)
  refine ⟨T, hfin.subset hTS, hTcard, Set.Triplewise.mono hTS htri, ?_, ?_⟩
  · intro U hU hUcard
    exact hcircle U (hU.trans hTS) hUcard
  · intro a ha b hb hab
    exact hdist (hTS ha) (hTS hb) hab

/-- The x-coordinates of the seven-point example, in the specified order. -/
def sevenX : Fin 7 → ℤ := ![0, 374400, 1081600, -453024, 426725, 569088, -439040]

/-- The y-coordinates of the seven-point example, in the specified order. -/
def sevenY : Fin 7 → ℤ := ![0, -2230800, -1488240, -1630200, -1630200, -1291680, -1308720]

/-- All 21 integer distances, with the diagonal and symmetric entries included.
Each entry is checked against the integer coordinate squared-distance equation below. -/
def sevenDistances : Fin 7 → Fin 7 → ℤ :=
  ![![0, 2262000, 1839760, 1691976, 1685125, 1411488, 1380400],
    ![2262000, 0, 1025440, 1022424, 602875, 959088, 1229600],
    ![1839760, 1025440, 0, 1541176, 670085, 548912, 1531200],
    ![1691976, 1022424, 1541176, 0, 879749, 1076712, 321784],
    ![1685125, 602875, 670085, 879749, 0, 367237, 923525],
    ![1411488, 959088, 548912, 1076712, 367237, 0, 1008272],
    ![1380400, 1229600, 1531200, 321784, 923525, 1008272, 0]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- Kernel-checked exact certificate for the seven given integer-coordinate points.
All ordered distinct triples and quadruples are checked, so in particular this
checks the 35 unordered triples and the 35 unordered quadruples. -/
def sevenCertificate : ExactCertificate 7 where
  x := sevenX
  y := sevenY
  d := sevenDistances
  coordinates_injective := by decide
  triple_nonzero := by decide
  circle_nonzero := by decide
  distance_nonneg := by decide
  distance_sq := by decide

/-- The explicit seven-point subset of the Euclidean plane. -/
def sevenPoints : Set Plane := sevenCertificate.points

/-- All required properties of the concrete witness, stated without the abstract wrapper. -/
theorem sevenPoints_spec :
    sevenPoints.Finite ∧ sevenPoints.ncard = 7 ∧ NonTrilinear sevenPoints ∧
    (∀ T ⊆ sevenPoints, T.ncard = 4 → ¬ Cospherical T) ∧
    sevenPoints.Pairwise (fun a b => dist a b ∈ Set.range (Int.cast : ℤ → ℝ)) := by
  refine ⟨sevenCertificate.points_finite, sevenCertificate.points_ncard,
    sevenCertificate.points_nonTrilinear, sevenCertificate.points_no_four_cospherical, ?_⟩
  intro a ha b hb _
  exact sevenCertificate.points_dist_integral ha hb

/-- Existence for seven points only; no assertion about arbitrary cardinalities. -/
theorem configuration_seven : Configuration 7 := sevenCertificate.configuration

/-- The seven-point certificate also gives every cardinality at most seven. -/
theorem configuration_of_le_seven {n : ℕ} (hn : n ≤ 7) : Configuration n :=
  configuration_seven.mono hn

end Erdos213Certificates

-- Trust audit: only the standard allowed axioms may appear below.
#print axioms Erdos213Certificates.tripleDet_eq_zero_of_collinear
#print axioms Erdos213Certificates.circleDet_eq_zero_of_cospherical
#print axioms Erdos213Certificates.ExactCertificate.dist_eq
#print axioms Erdos213Certificates.ExactCertificate.configuration
#print axioms Erdos213Certificates.Configuration.mono
#print axioms Erdos213Certificates.sevenCertificate
#print axioms Erdos213Certificates.sevenPoints_spec
#print axioms Erdos213Certificates.configuration_seven
#print axioms Erdos213Certificates.configuration_of_le_seven
