import Submission.Support

/-!
# Coordinate certificates with an arbitrary positive integer characteristic

For `D : ℕ`, the integer pair `(a,b)` represents the Euclidean point
`(a, Real.sqrt D * b)`.  The squared norm is therefore `a^2 + D*b^2`.
Nonzero integer orientation and weighted circle determinants, together with
nonnegative integer square-root certificates for distances, give the full
`Support.Configuration` predicate for every cardinality.  Only `0 < D` is
required: there is no squarefreeness or characteristic-one restriction.

This scratch file imports only `Submission.Support`; it does not modify or
import either target theorem of Erdős problem 213.
-/

open EuclideanGeometry

namespace Support

/-- The quadratic-coordinate point with physical coordinates `(a, √D * b)`. -/
noncomputable def quadraticPoint (D : ℕ) (a b : ℤ) : Plane :=
  !₂[(a : ℝ), Real.sqrt (D : ℝ) * (b : ℝ)]

@[simp] theorem quadraticPoint_zero (D : ℕ) (a b : ℤ) :
    quadraticPoint D a b 0 = (a : ℝ) := rfl

@[simp] theorem quadraticPoint_one (D : ℕ) (a b : ℤ) :
    quadraticPoint D a b 1 = Real.sqrt (D : ℝ) * (b : ℝ) := rfl

/-- The translated circle determinant for the norm `x² + D*y²`.
The weight is generic so that the integer certificate and real identity use
exactly the same polynomial. -/
def weightedCircle {ι R : Type*} [CommRing R] (D : R) (x y : ι → R)
    (i j k l : ι) : R :=
  let ux := x j - x i
  let uy := y j - y i
  let vx := x k - x i
  let vy := y k - y i
  let wx := x l - x i
  let wy := y l - y i
  (ux ^ 2 + D * uy ^ 2) * (vx * wy - vy * wx) -
    ux * ((vx ^ 2 + D * vy ^ 2) * wy - vy * (wx ^ 2 + D * wy ^ 2)) +
    uy * ((vx ^ 2 + D * vy ^ 2) * wx - vx * (wx ^ 2 + D * wy ^ 2))

@[simp] theorem weightedCircle_one {ι R : Type*} [CommRing R]
    (x y : ι → R) (i j k l : ι) :
    weightedCircle 1 x y i j k l = circle x y i j k l := by
  simp [weightedCircle, circle]

/-- The exact squared-distance formula, including the degenerate case `D = 0`. -/
theorem quadraticPoint_dist_sq (D : ℕ) (a b c e : ℤ) :
    dist (quadraticPoint D a b) (quadraticPoint D c e) ^ 2 =
      (((a - c) ^ 2 + (D : ℤ) * (b - e) ^ 2 : ℤ) : ℝ) := by
  rw [plane_dist_sq]
  simp only [quadraticPoint_zero, quadraticPoint_one, Int.cast_add, Int.cast_sub,
    Int.cast_pow, Int.cast_mul, Int.cast_natCast]
  rw [← mul_sub, mul_pow, Real.sq_sqrt (Nat.cast_nonneg D)]

/-- The exact Euclidean distance without assuming an integer square certificate. -/
theorem quadraticPoint_dist_sqrt (D : ℕ) (a b c e : ℤ) :
    dist (quadraticPoint D a b) (quadraticPoint D c e) =
      Real.sqrt (((a - c) ^ 2 + (D : ℤ) * (b - e) ^ 2 : ℤ) : ℝ) := by
  rw [← quadraticPoint_dist_sq, Real.sqrt_sq dist_nonneg]

/-- A nonnegative integer square certificate gives the actual, not just squared,
Euclidean distance. -/
theorem quadraticPoint_dist {D : ℕ} {a b c e r : ℤ}
    (hsq : (a - c) ^ 2 + (D : ℤ) * (b - e) ^ 2 = r ^ 2) (hr : 0 ≤ r) :
    dist (quadraticPoint D a b) (quadraticPoint D c e) = (r : ℝ) := by
  apply (sq_eq_sq₀ dist_nonneg (by exact_mod_cast hr)).mp
  rw [quadraticPoint_dist_sq, hsq, Int.cast_pow]

/-- Positivity of the characteristic makes the coordinate embedding injective. -/
@[simp] theorem quadraticPoint_inj {D : ℕ} (hD : 0 < D) {a b c e : ℤ} :
    quadraticPoint D a b = quadraticPoint D c e ↔ a = c ∧ b = e := by
  have hs : Real.sqrt (D : ℝ) ≠ 0 :=
    (Real.sqrt_pos.mpr (by exact_mod_cast hD)).ne'
  constructor
  · intro h
    have h0 := congrArg (fun p : Plane => p 0) h
    have h1 := congrArg (fun p : Plane => p 1) h
    simp only [quadraticPoint_zero, quadraticPoint_one] at h0 h1
    have h1' := mul_left_cancel₀ hs h1
    exact ⟨by exact_mod_cast h0, by exact_mod_cast h1'⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- The real orientation is `√D` times the integer orientation. -/
theorem quadraticPoint_orient {ι : Type*} (D : ℕ) (x y : ι → ℤ) (i j k : ι) :
    orient (fun t => quadraticPoint D (x t) (y t) 0)
      (fun t => quadraticPoint D (x t) (y t) 1) i j k =
        Real.sqrt (D : ℝ) * ((orient x y i j k : ℤ) : ℝ) := by
  simp only [orient, quadraticPoint_zero, quadraticPoint_one,
    Int.cast_sub, Int.cast_mul]
  ring

/-- Scaling the second coordinate converts the usual circle determinant into
the weighted one, with a single additional factor of the scale. -/
theorem circle_mul_y {ι R : Type*} [CommRing R] (s : R) (x y : ι → R)
    (i j k l : ι) :
    circle x (fun t => s * y t) i j k l =
      s * weightedCircle (s ^ 2) x y i j k l := by
  dsimp only [circle, weightedCircle]
  ring

/-- The real circle determinant is `√D` times the integer weighted determinant. -/
theorem quadraticPoint_circle {ι : Type*} (D : ℕ) (x y : ι → ℤ) (i j k l : ι) :
    circle (fun t => quadraticPoint D (x t) (y t) 0)
      (fun t => quadraticPoint D (x t) (y t) 1) i j k l =
        Real.sqrt (D : ℝ) * ((weightedCircle (D : ℤ) x y i j k l : ℤ) : ℝ) := by
  change circle (fun t => (x t : ℝ)) (fun t => Real.sqrt (D : ℝ) * (y t : ℝ))
    i j k l = _
  rw [circle_mul_y, Real.sq_sqrt (Nat.cast_nonneg D)]
  simp only [weightedCircle, Int.cast_add, Int.cast_sub, Int.cast_mul,
    Int.cast_pow, Int.cast_natCast]

/-- Collinearity of quadratic-coordinate points forces the integer orientation
to vanish. -/
theorem quadratic_orient_eq_zero_of_collinear {ι : Type*} {D : ℕ} (hD : 0 < D)
    (x y : ι → ℤ) (i j k : ι)
    (h : Collinear ℝ ({quadraticPoint D (x i) (y i), quadraticPoint D (x j) (y j),
      quadraticPoint D (x k) (y k)} : Set Plane)) :
    orient x y i j k = 0 := by
  have hz := orient_eq_zero_of_collinear h
  change orient (fun t => quadraticPoint D (x t) (y t) 0)
    (fun t => quadraticPoint D (x t) (y t) 1) i j k = 0 at hz
  rw [quadraticPoint_orient] at hz
  have hs : Real.sqrt (D : ℝ) ≠ 0 :=
    (Real.sqrt_pos.mpr (by exact_mod_cast hD)).ne'
  have hz' := (mul_eq_zero.mp hz).resolve_left hs
  exact Int.cast_eq_zero.mp hz'

/-- Nonzero integer orientation excludes collinearity for every `D > 0`. -/
theorem quadratic_not_collinear {ι : Type*} {D : ℕ} (hD : 0 < D)
    (x y : ι → ℤ) (i j k : ι) (h : orient x y i j k ≠ 0) :
    ¬ Collinear ℝ ({quadraticPoint D (x i) (y i), quadraticPoint D (x j) (y j),
      quadraticPoint D (x k) (y k)} : Set Plane) :=
  fun hc => h (quadratic_orient_eq_zero_of_collinear hD x y i j k hc)

/-- A cospherical set forces every weighted circle determinant of four of its
quadratic-coordinate points to vanish. -/
theorem quadratic_circle_eq_zero_of_cospherical {ι : Type*} {D : ℕ} (hD : 0 < D)
    (x y : ι → ℤ) (i j k l : ι) {Q : Set Plane} (hQ : Cospherical Q)
    (hi : quadraticPoint D (x i) (y i) ∈ Q) (hj : quadraticPoint D (x j) (y j) ∈ Q)
    (hk : quadraticPoint D (x k) (y k) ∈ Q) (hl : quadraticPoint D (x l) (y l) ∈ Q) :
    weightedCircle (D : ℤ) x y i j k l = 0 := by
  have hz := circle_eq_zero_of_cospherical hQ hi hj hk hl
  change circle (fun t => quadraticPoint D (x t) (y t) 0)
    (fun t => quadraticPoint D (x t) (y t) 1) i j k l = 0 at hz
  rw [quadraticPoint_circle] at hz
  have hs : Real.sqrt (D : ℝ) ≠ 0 :=
    (Real.sqrt_pos.mpr (by exact_mod_cast hD)).ne'
  have hz' := (mul_eq_zero.mp hz).resolve_left hs
  exact Int.cast_eq_zero.mp hz'

/-- A nonzero weighted circle certificate excludes any cospherical set
containing the four points. -/
theorem quadratic_circle_ne_zero {ι : Type*} {D : ℕ} (hD : 0 < D)
    (x y : ι → ℤ) (i j k l : ι) (h : weightedCircle (D : ℤ) x y i j k l ≠ 0)
    {Q : Set Plane}
    (hi : quadraticPoint D (x i) (y i) ∈ Q) (hj : quadraticPoint D (x j) (y j) ∈ Q)
    (hk : quadraticPoint D (x k) (y k) ∈ Q) (hl : quadraticPoint D (x l) (y l) ∈ Q) :
    ¬ Cospherical Q :=
  fun hc => h (quadratic_circle_eq_zero_of_cospherical hD x y i j k l hc hi hj hk hl)

/-- The set represented by an indexed quadratic-coordinate certificate. -/
def quadraticSet {ι : Type*} (D : ℕ) (x y : ι → ℤ) : Set Plane :=
  Set.range (fun i => quadraticPoint D (x i) (y i))

theorem quadraticSet_finite {ι : Type*} [Finite ι] (D : ℕ) (x y : ι → ℤ) :
    (quadraticSet D x y).Finite := Set.finite_range _

theorem quadraticMap_injective {ι : Type*} {D : ℕ} (hD : 0 < D) (x y : ι → ℤ)
    (hinj : Function.Injective (fun i => (x i, y i))) :
    Function.Injective (fun i => quadraticPoint D (x i) (y i)) := by
  intro i j h
  apply hinj
  obtain ⟨hx, hy⟩ := (quadraticPoint_inj hD).mp h
  exact Prod.ext hx hy

theorem quadraticSet_ncard {ι : Type*} {D : ℕ} (hD : 0 < D) (x y : ι → ℤ)
    (hinj : Function.Injective (fun i => (x i, y i))) :
    (quadraticSet D x y).ncard = Nat.card ι :=
  Set.ncard_range_of_injective (quadraticMap_injective hD x y hinj)

/-- The distance certificates apply to all pairs, including the zero diagonal. -/
theorem quadraticSet_integerDistances {ι : Type*} (D : ℕ) (x y : ι → ℤ)
    (r : ι → ι → ℤ)
    (hsq : ∀ i j, (x i - x j) ^ 2 + (D : ℤ) * (y i - y j) ^ 2 = r i j ^ 2)
    (hpos : ∀ i j, 0 ≤ r i j) :
    (quadraticSet D x y).Pairwise (fun p q => dist p q ∈ Set.range Int.cast) := by
  rintro p ⟨i, rfl⟩ q ⟨j, rfl⟩ _
  exact ⟨r i j, (quadraticPoint_dist (hsq i j) (hpos i j)).symm⟩

/-- Distinct-triple orientation certificates give the exact `NonTrilinear`
predicate used by `Configuration`. -/
theorem quadraticSet_nonTrilinear {ι : Type*} {D : ℕ} (hD : 0 < D) (x y : ι → ℤ)
    (horient : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → orient x y i j k ≠ 0) :
    NonTrilinear (quadraticSet D x y) := by
  rintro p ⟨i, rfl⟩ q ⟨j, rfl⟩ r ⟨k, rfl⟩ hij hjk hik
  apply quadratic_not_collinear hD x y i j k
  apply horient i j k
  · exact fun h => hij (congrArg (fun t => quadraticPoint D (x t) (y t)) h)
  · exact fun h => hjk (congrArg (fun t => quadraticPoint D (x t) (y t)) h)
  · exact fun h => hik (congrArg (fun t => quadraticPoint D (x t) (y t)) h)

/-- Distinct-quadruple weighted circle certificates exclude every four-element
cospherical subset, not just a particular enumeration of quadruples. -/
theorem quadraticSet_noFourCospherical {ι : Type*} [Finite ι] {D : ℕ}
    (hD : 0 < D) (x y : ι → ℤ)
    (hcircle : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      weightedCircle (D : ℤ) x y i j k l ≠ 0) :
    ∀ Q : Set Plane, Q ⊆ quadraticSet D x y ∧ Q.ncard = 4 → ¬ Cospherical Q := by
  rintro Q ⟨hQ, hcard⟩
  have hfin : Q.Finite := (quadraticSet_finite D x y).subset hQ
  obtain ⟨a, b, c, e, ha, hb, hc, he, hab, hac, hae, hbc, hbe, hce⟩ :=
    (Set.three_lt_ncard_iff hfin).mp (by omega)
  obtain ⟨i, rfl⟩ := hQ ha
  obtain ⟨j, rfl⟩ := hQ hb
  obtain ⟨k, rfl⟩ := hQ hc
  obtain ⟨l, rfl⟩ := hQ he
  apply quadratic_circle_ne_zero hD x y i j k l _ ha hb hc he
  apply hcircle i j k l
  · exact fun h => hab (congrArg (fun t => quadraticPoint D (x t) (y t)) h)
  · exact fun h => hac (congrArg (fun t => quadraticPoint D (x t) (y t)) h)
  · exact fun h => hae (congrArg (fun t => quadraticPoint D (x t) (y t)) h)
  · exact fun h => hbc (congrArg (fun t => quadraticPoint D (x t) (y t)) h)
  · exact fun h => hbe (congrArg (fun t => quadraticPoint D (x t) (y t)) h)
  · exact fun h => hce (congrArg (fun t => quadraticPoint D (x t) (y t)) h)

/-- The unrestricted positive-characteristic integer certificate bridge.
Injectivity is required only of coordinate pairs, and `n` may be any natural
number, including zero.  No squarefreeness hypothesis is used. -/
theorem quadratic_configuration (D : ℕ) (hD : 0 < D) {n : ℕ}
    (x y : Fin n → ℤ) (r : Fin n → Fin n → ℤ)
    (hsq : ∀ i j, (x i - x j) ^ 2 + (D : ℤ) * (y i - y j) ^ 2 = r i j ^ 2)
    (hpos : ∀ i j, 0 ≤ r i j)
    (hinj : Function.Injective (fun i => (x i, y i)))
    (horient : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → orient x y i j k ≠ 0)
    (hcircle : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      weightedCircle (D : ℤ) x y i j k l ≠ 0) :
    Configuration (quadraticSet D x y) n := by
  refine ⟨quadraticSet_finite D x y, ?_, quadraticSet_nonTrilinear hD x y horient,
    quadraticSet_noFourCospherical hD x y hcircle,
    quadraticSet_integerDistances D x y r hsq hpos⟩
  simpa using quadraticSet_ncard hD x y hinj

/-- Existential form, immediately usable wherever `∃ S, Configuration S n`
is the goal. -/
theorem exists_configuration_of_quadratic (D : ℕ) (hD : 0 < D) {n : ℕ}
    (x y : Fin n → ℤ) (r : Fin n → Fin n → ℤ)
    (hsq : ∀ i j, (x i - x j) ^ 2 + (D : ℤ) * (y i - y j) ^ 2 = r i j ^ 2)
    (hpos : ∀ i j, 0 ≤ r i j)
    (hinj : Function.Injective (fun i => (x i, y i)))
    (horient : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → orient x y i j k ≠ 0)
    (hcircle : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      weightedCircle (D : ℤ) x y i j k l ≠ 0) :
    ∃ S : Set Plane, Configuration S n :=
  ⟨quadraticSet D x y, quadratic_configuration D hD x y r hsq hpos hinj horient hcircle⟩

/-
## The characteristic-2002 heptagon

The data below are the points
`0, 2u², 2v², 2(u-v)², uv, u(u-v), -v(u-v)` for
`u = 68`, `v = (535 + 30√(-2002))/17`, multiplied by `289`.
An algebraic coordinate `x + y√(-2002)` is embedded as `(x, y√2002)`.
Thus the stored coordinates and all distances are integers; the physical
second coordinates are not asserted to be integers.

The unscaled table is the diameter-22270 heptagon recorded in
`/workspace/erdos213_operations/findings.md`, §2.3 (Kreisel–Kurz,
arXiv:0804.1303).  The scaled diameter is `289 * 22270 = 6436030`.
All arithmetic certificates below are checked by kernel reduction.
-/

namespace Quadratic2002

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The first coordinates after clearing the common denominator `289`. -/
def x : Fin 7 → ℤ := ![0, 2672672, -3031150, -2832318, 618460, 717876, -2134035]

/-- The coefficients of `√2002`, after the same scaling by `289`. -/
def y : Fin 7 → ℤ := ![0, 0, 64200, -74520, 34680, -34680, -2580]

/-- Distances before scaling, in the order of the displayed source construction. -/
def sourceDistance : Fin 7 → Fin 7 → ℤ :=
  ![![0, 9248, 14450, 15138, 5780, 5916, 7395],
    ![9248, 0, 22098, 22270, 8908, 8636, 16637],
    ![14450, 22098, 0, 21488, 13430, 20066, 10795],
    ![15138, 22270, 21488, 0, 20698, 13746, 11397],
    ![5780, 8908, 13430, 20698, 0, 10744, 11135],
    ![5916, 8636, 20066, 13746, 10744, 0, 11049],
    ![7395, 16637, 10795, 11397, 11135, 11049, 0]]

/-- Distances after scaling the coordinates by `289`. -/
def r (i j : Fin 7) : ℤ := 289 * sourceDistance i j

theorem distance_squares : ∀ i j : Fin 7,
    (x i - x j) ^ 2 + (2002 : ℤ) * (y i - y j) ^ 2 = r i j ^ 2 := by decide

theorem distance_nonnegative : ∀ i j : Fin 7, 0 ≤ r i j := by decide

theorem coordinates_injective : Function.Injective (fun i => (x i, y i)) := by decide

/-- Every distinct ordered triple, not merely increasing triples, is certified. -/
theorem orientation_cert : ∀ i j k : Fin 7,
    i ≠ j → j ≠ k → i ≠ k → orient x y i j k ≠ 0 := by decide

/-- Every distinct ordered quadruple is certified using the weight `2002`. -/
theorem circle_cert : ∀ i j k l : Fin 7,
    i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      weightedCircle (2002 : ℤ) x y i j k l ≠ 0 := by decide

/-- The actual Euclidean distances are the source distances multiplied by `289`. -/
theorem distance_eq (i j : Fin 7) :
    dist (quadraticPoint 2002 (x i) (y i)) (quadraticPoint 2002 (x j) (y j)) =
      289 * (sourceDistance i j : ℝ) := by
  rw [quadraticPoint_dist (distance_squares i j) (distance_nonnegative i j)]
  simp [r]

/-- A full seven-point configuration in characteristic `2002`. -/
theorem configuration : Configuration (quadraticSet 2002 x y) 7 :=
  quadratic_configuration 2002 (by decide) x y r distance_squares distance_nonnegative
    coordinates_injective orientation_cert circle_cert

/-- This example also gives all smaller cardinalities, but no unbounded-size claim. -/
theorem exists_configuration_le_seven {n : ℕ} (hn : n ≤ 7) :
    ∃ S : Set Plane, Configuration S n :=
  exists_configuration_mono ⟨_, configuration⟩ hn

end Quadratic2002

end Support
